From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2024.P11362 Require Import assign_c_program.
From SimpleC.Verification.BuiltIn Require Import common_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import common_strategy_proof.
From SimpleC.Verification.BuiltIn Require Import int_array_strategy_goal.
From SimpleC.Verification.BuiltIn Require Import int_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2024.P11362 Require Import assign_c_program_spec.
Import assign_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Export SimpleC.EE.LLM_bench.NOIP.y2024.P11362.assign_lib.
Local Open Scope sac_scope.

(*----- Function mod_power -----*)

Definition mod_power_safety_wit_1 :=
forall (base: Z) (exponent: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < 1000000007)) (PreH3 : (0 <= exponent)) (PreH4 : (exponent <= 1000000000)),
  ((( &( "result" ) )) # Int64  |->_)
  **  ((( &( "base" ) )) # Int64  |-> base)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mod_power_safety_wit_2 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < 1000000007)) (PreH3 : (0 <= exponent)) (PreH4 : (exponent <= 1000000000)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < 1000000007)) (PreH7 : (0 <= exponent_2)) (PreH8 : (exponent_2 <= exponent)) (PreH9 : (0 <= result)) (PreH10 : (result < 1000000007)) (PreH11 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mod_power_safety_wit_3 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 > 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 1000000007)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 1000000000)) (PreH6 : (0 <= base_2)) (PreH7 : (base_2 < 1000000007)) (PreH8 : (0 <= exponent_2)) (PreH9 : (exponent_2 <= exponent)) (PreH10 : (0 <= result)) (PreH11 : (result < 1000000007)) (PreH12 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ ((exponent_2 <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition mod_power_safety_wit_4 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 > 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 1000000007)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 1000000000)) (PreH6 : (0 <= base_2)) (PreH7 : (base_2 < 1000000007)) (PreH8 : (0 <= exponent_2)) (PreH9 : (exponent_2 <= exponent)) (PreH10 : (0 <= result)) (PreH11 : (result < 1000000007)) (PreH12 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mod_power_safety_wit_5 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 > 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 1000000007)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 1000000000)) (PreH6 : (0 <= base_2)) (PreH7 : (base_2 < 1000000007)) (PreH8 : (0 <= exponent_2)) (PreH9 : (exponent_2 <= exponent)) (PreH10 : (0 <= result)) (PreH11 : (result < 1000000007)) (PreH12 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mod_power_safety_wit_6 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ (((result * base_2 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition mod_power_safety_wit_7 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ ((result * base_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (result * base_2 )) ”
.

Definition mod_power_safety_wit_8 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition mod_power_safety_wit_9 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> ((result * base_2 ) % ( 1000000007 ) ))
|--
  “ (((base_2 * base_2 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition mod_power_safety_wit_10 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> ((result * base_2 ) % ( 1000000007 ) ))
|--
  “ ((base_2 * base_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (base_2 * base_2 )) ”
.

Definition mod_power_safety_wit_11 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> ((result * base_2 ) % ( 1000000007 ) ))
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition mod_power_safety_wit_12 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ (((base_2 * base_2 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition mod_power_safety_wit_13 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ ((base_2 * base_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (base_2 * base_2 )) ”
.

Definition mod_power_safety_wit_14 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> base_2)
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition mod_power_safety_wit_15 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> ((base_2 * base_2 ) % ( 1000000007 ) ))
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> ((result * base_2 ) % ( 1000000007 ) ))
|--
  “ ((exponent_2 <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition mod_power_safety_wit_16 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> ((base_2 * base_2 ) % ( 1000000007 ) ))
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> ((result * base_2 ) % ( 1000000007 ) ))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mod_power_safety_wit_17 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> ((base_2 * base_2 ) % ( 1000000007 ) ))
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ ((exponent_2 <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition mod_power_safety_wit_18 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((( &( "base" ) )) # Int64  |-> ((base_2 * base_2 ) % ( 1000000007 ) ))
  **  ((( &( "exponent" ) )) # Int64  |-> exponent_2)
  **  ((( &( "result" ) )) # Int64  |-> result)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mod_power_entail_wit_1 :=
(
forall (base: Z) (exponent: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < 1000000007)) (PreH3 : (0 <= exponent)) (PreH4 : (exponent <= 1000000000)),
  TT && emp 
|--
  “ (0 <= base) ”
  &&  “ (base < 1000000007) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 1000000000) ”
  &&  “ (0 <= base) ”
  &&  “ (base < 1000000007) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= exponent) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < 1000000007) ”
  &&  “ (ModularPowerProgress base exponent 1000000007 base exponent 1 ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < 1000000007)) (PreH3 : (0 <= exponent)) (PreH4 : (exponent <= 1000000000)),
  TT && emp 
|--
  “ (ModularPowerProgress base exponent 1000000007 base exponent 1 ) ”
  &&  emp
).

Definition mod_power_entail_wit_1_split_goal_1 :=
forall (base: Z) (exponent: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < 1000000007)) (PreH3 : (0 <= exponent)) (PreH4 : (exponent <= 1000000000)),
  (ModularPowerProgress base exponent 1000000007 base exponent 1 )
.

Definition mod_power_entail_wit_2_1 :=
(
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  TT && emp 
|--
  “ (0 <= base) ”
  &&  “ (base < 1000000007) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 1000000000) ”
  &&  “ (0 <= ((base_2 * base_2 ) % ( 1000000007 ) )) ”
  &&  “ (((base_2 * base_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= (exponent_2 ÷ 2 )) ”
  &&  “ ((exponent_2 ÷ 2 ) <= exponent) ”
  &&  “ (0 <= ((result * base_2 ) % ( 1000000007 ) )) ”
  &&  “ (((result * base_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (ModularPowerProgress base exponent 1000000007 ((base_2 * base_2 ) % ( 1000000007 ) ) (exponent_2 ÷ 2 ) ((result * base_2 ) % ( 1000000007 ) ) ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  TT && emp 
|--
  “ (ModularPowerProgress base exponent 1000000007 ((base_2 * base_2 ) % ( 1000000007 ) ) (exponent_2 ÷ 2 ) ((result * base_2 ) % ( 1000000007 ) ) ) ”
  &&  “ (((result * base_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((result * base_2 ) % ( 1000000007 ) )) ”
  &&  “ ((exponent_2 ÷ 2 ) <= exponent) ”
  &&  “ (0 <= (exponent_2 ÷ 2 )) ”
  &&  “ (((base_2 * base_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((base_2 * base_2 ) % ( 1000000007 ) )) ”
  &&  emp
).

Definition mod_power_entail_wit_2_1_split_goal_1 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (ModularPowerProgress base exponent 1000000007 ((base_2 * base_2 ) % ( 1000000007 ) ) (exponent_2 ÷ 2 ) ((result * base_2 ) % ( 1000000007 ) ) )
.

Definition mod_power_entail_wit_2_1_split_goal_2 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (((result * base_2 ) % ( 1000000007 ) ) < 1000000007)
.

Definition mod_power_entail_wit_2_1_split_goal_3 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (0 <= ((result * base_2 ) % ( 1000000007 ) ))
.

Definition mod_power_entail_wit_2_1_split_goal_4 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((exponent_2 ÷ 2 ) <= exponent)
.

Definition mod_power_entail_wit_2_1_split_goal_5 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (0 <= (exponent_2 ÷ 2 ))
.

Definition mod_power_entail_wit_2_1_split_goal_6 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (((base_2 * base_2 ) % ( 1000000007 ) ) < 1000000007)
.

Definition mod_power_entail_wit_2_1_split_goal_7 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (0 <= ((base_2 * base_2 ) % ( 1000000007 ) ))
.

Definition mod_power_entail_wit_2_2 :=
(
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  TT && emp 
|--
  “ (0 <= base) ”
  &&  “ (base < 1000000007) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 1000000000) ”
  &&  “ (0 <= ((base_2 * base_2 ) % ( 1000000007 ) )) ”
  &&  “ (((base_2 * base_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= (exponent_2 ÷ 2 )) ”
  &&  “ ((exponent_2 ÷ 2 ) <= exponent) ”
  &&  “ (0 <= result) ”
  &&  “ (result < 1000000007) ”
  &&  “ (ModularPowerProgress base exponent 1000000007 ((base_2 * base_2 ) % ( 1000000007 ) ) (exponent_2 ÷ 2 ) result ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  TT && emp 
|--
  “ (ModularPowerProgress base exponent 1000000007 ((base_2 * base_2 ) % ( 1000000007 ) ) (exponent_2 ÷ 2 ) result ) ”
  &&  “ ((exponent_2 ÷ 2 ) <= exponent) ”
  &&  “ (0 <= (exponent_2 ÷ 2 )) ”
  &&  “ (((base_2 * base_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((base_2 * base_2 ) % ( 1000000007 ) )) ”
  &&  emp
).

Definition mod_power_entail_wit_2_2_split_goal_1 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (ModularPowerProgress base exponent 1000000007 ((base_2 * base_2 ) % ( 1000000007 ) ) (exponent_2 ÷ 2 ) result )
.

Definition mod_power_entail_wit_2_2_split_goal_2 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  ((exponent_2 ÷ 2 ) <= exponent)
.

Definition mod_power_entail_wit_2_2_split_goal_3 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (0 <= (exponent_2 ÷ 2 ))
.

Definition mod_power_entail_wit_2_2_split_goal_4 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (((base_2 * base_2 ) % ( 1000000007 ) ) < 1000000007)
.

Definition mod_power_entail_wit_2_2_split_goal_5 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (0 <= base)) (PreH4 : (base < 1000000007)) (PreH5 : (0 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : (0 <= base_2)) (PreH8 : (base_2 < 1000000007)) (PreH9 : (0 <= exponent_2)) (PreH10 : (exponent_2 <= exponent)) (PreH11 : (0 <= result)) (PreH12 : (result < 1000000007)) (PreH13 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (0 <= ((base_2 * base_2 ) % ( 1000000007 ) ))
.

Definition mod_power_return_wit_1 :=
(
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 <= 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 1000000007)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 1000000000)) (PreH6 : (0 <= base_2)) (PreH7 : (base_2 < 1000000007)) (PreH8 : (0 <= exponent_2)) (PreH9 : (exponent_2 <= exponent)) (PreH10 : (0 <= result)) (PreH11 : (result < 1000000007)) (PreH12 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  TT && emp 
|--
  “ (0 <= result) ”
  &&  “ (result < 1000000007) ”
  &&  “ (ModularPower base exponent 1000000007 result ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 <= 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 1000000007)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 1000000000)) (PreH6 : (0 <= base_2)) (PreH7 : (base_2 < 1000000007)) (PreH8 : (0 <= exponent_2)) (PreH9 : (exponent_2 <= exponent)) (PreH10 : (0 <= result)) (PreH11 : (result < 1000000007)) (PreH12 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  TT && emp 
|--
  “ (ModularPower base exponent 1000000007 result ) ”
  &&  emp
).

Definition mod_power_return_wit_1_split_goal_1 :=
forall (base: Z) (exponent: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 <= 0)) (PreH2 : (0 <= base)) (PreH3 : (base < 1000000007)) (PreH4 : (0 <= exponent)) (PreH5 : (exponent <= 1000000000)) (PreH6 : (0 <= base_2)) (PreH7 : (base_2 < 1000000007)) (PreH8 : (0 <= exponent_2)) (PreH9 : (exponent_2 <= exponent)) (PreH10 : (0 <= result)) (PreH11 : (result < 1000000007)) (PreH12 : (ModularPowerProgress base exponent 1000000007 base_2 exponent_2 result )),
  (ModularPower base exponent 1000000007 result )
.

(*----- Function merge_constraints -----*)

Definition merge_constraints_safety_wit_1 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition merge_constraints_safety_wit_2 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_constraints_safety_wit_3 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition merge_constraints_safety_wit_4 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_constraints_safety_wit_5 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition merge_constraints_safety_wit_6 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_constraints_safety_wit_7 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition merge_constraints_safety_wit_8 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_constraints_safety_wit_9 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (i = middle)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ False ”
.

Definition merge_constraints_safety_wit_10 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition merge_constraints_safety_wit_11 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_constraints_safety_wit_12 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition merge_constraints_safety_wit_13 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_constraints_safety_wit_14 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition merge_constraints_safety_wit_15 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_constraints_safety_wit_16 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition merge_constraints_safety_wit_17 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition merge_constraints_entail_wit_1 :=
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z)  (PreH1 : (0 <= lo)) (PreH2 : (lo <= middle)) (PreH3 : (middle <= hi)) (PreH4 : (hi <= size)) (PreH5 : (size <= 100000)) (PreH6 : (ParallelConstraintArrays size p d )) (PreH7 : (ParallelConstraintArrays size old_wp old_wd )) (PreH8 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH9 : (increasing ((@sublist Z) (middle) (hi) (p)) )),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size old_wp )
  **  (IntArray.full work_values size old_wd )
|--
  EX (wp: (@list Z))  (wd: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (lo = ((lo + middle ) - middle )) ”
  &&  “ (lo <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi lo middle lo ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (lo) (size) (wp)) = ((@sublist Z) (lo) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (lo) (size) (wd)) = ((@sublist Z) (lo) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
) \/
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z)  (PreH1 : (0 <= lo)) (PreH2 : (lo <= middle)) (PreH3 : (middle <= hi)) (PreH4 : (hi <= size)) (PreH5 : (size <= 100000)) (PreH6 : (ParallelConstraintArrays size p d )) (PreH7 : (ParallelConstraintArrays size old_wp old_wd )) (PreH8 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH9 : (increasing ((@sublist Z) (middle) (hi) (p)) )),
  TT && emp 
|--
  “ (MergedPrefix p d old_wp old_wd lo middle hi lo middle lo ) ”
  &&  emp
).

Definition merge_constraints_entail_wit_1_split_goal_1 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z)  (PreH1 : (0 <= lo)) (PreH2 : (lo <= middle)) (PreH3 : (middle <= hi)) (PreH4 : (hi <= size)) (PreH5 : (size <= 100000)) (PreH6 : (ParallelConstraintArrays size p d )) (PreH7 : (ParallelConstraintArrays size old_wp old_wd )) (PreH8 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH9 : (increasing ((@sublist Z) (middle) (hi) (p)) )),
  (MergedPrefix p d old_wp old_wd lo middle hi lo middle lo )
.

Definition merge_constraints_entail_wit_2_1 :=
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
|--
  EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ ((k + 1 ) = (((i + 1 ) + j ) - middle )) ”
  &&  “ (lo <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi (i + 1 ) j (k + 1 ) ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wp_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wp))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wd_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 )
) \/
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  TT && emp 
|--
  “ (((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth i d 0)) (wd)))) = ((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (old_wd))) ”
  &&  “ (((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth i p 0)) (wp)))) = ((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth i d 0)) (wd)))) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (0) (lo) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth i p 0)) (wp)))) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (MergedPrefix p d ((@replace_Znth Z) (((i + j ) - middle )) ((Znth i p 0)) (wp)) ((@replace_Znth Z) (((i + j ) - middle )) ((Znth i d 0)) (wd)) lo middle hi (i + 1 ) j (((i + j ) - middle ) + 1 ) ) ”
  &&  “ (ParallelConstraintArrays size ((@replace_Znth Z) (((i + j ) - middle )) ((Znth i p 0)) (wp)) ((@replace_Znth Z) (((i + j ) - middle )) ((Znth i d 0)) (wd)) ) ”
  &&  emp
).

Definition merge_constraints_entail_wit_2_1_split_goal_1 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth i d 0)) (wd)))) = ((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (old_wd)))
.

Definition merge_constraints_entail_wit_2_1_split_goal_2 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth i p 0)) (wp)))) = ((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (old_wp)))
.

Definition merge_constraints_entail_wit_2_1_split_goal_3 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) (0) (lo) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth i d 0)) (wd)))) = ((@sublist Z) (0) (lo) (old_wd)))
.

Definition merge_constraints_entail_wit_2_1_split_goal_4 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) (0) (lo) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth i p 0)) (wp)))) = ((@sublist Z) (0) (lo) (old_wp)))
.

Definition merge_constraints_entail_wit_2_1_split_goal_5 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (MergedPrefix p d ((@replace_Znth Z) (((i + j ) - middle )) ((Znth i p 0)) (wp)) ((@replace_Znth Z) (((i + j ) - middle )) ((Znth i d 0)) (wd)) lo middle hi (i + 1 ) j (((i + j ) - middle ) + 1 ) )
.

Definition merge_constraints_entail_wit_2_1_split_goal_6 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (ParallelConstraintArrays size ((@replace_Znth Z) (((i + j ) - middle )) ((Znth i p 0)) (wp)) ((@replace_Znth Z) (((i + j ) - middle )) ((Znth i d 0)) (wd)) )
.

Definition merge_constraints_entail_wit_2_2 :=
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
|--
  EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= hi) ”
  &&  “ ((k + 1 ) = ((i + (j + 1 ) ) - middle )) ”
  &&  “ (lo <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi i (j + 1 ) (k + 1 ) ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wp_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wp))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wd_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 )
) \/
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  TT && emp 
|--
  “ (((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth j d 0)) (wd)))) = ((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (old_wd))) ”
  &&  “ (((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth j p 0)) (wp)))) = ((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth j d 0)) (wd)))) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (0) (lo) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth j p 0)) (wp)))) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (MergedPrefix p d ((@replace_Znth Z) (((i + j ) - middle )) ((Znth j p 0)) (wp)) ((@replace_Znth Z) (((i + j ) - middle )) ((Znth j d 0)) (wd)) lo middle hi i (j + 1 ) (((i + j ) - middle ) + 1 ) ) ”
  &&  “ (ParallelConstraintArrays size ((@replace_Znth Z) (((i + j ) - middle )) ((Znth j p 0)) (wp)) ((@replace_Znth Z) (((i + j ) - middle )) ((Znth j d 0)) (wd)) ) ”
  &&  emp
).

Definition merge_constraints_entail_wit_2_2_split_goal_1 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth j d 0)) (wd)))) = ((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (old_wd)))
.

Definition merge_constraints_entail_wit_2_2_split_goal_2 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth j p 0)) (wp)))) = ((@sublist Z) ((((i + j ) - middle ) + 1 )) (size) (old_wp)))
.

Definition merge_constraints_entail_wit_2_2_split_goal_3 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) (0) (lo) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth j d 0)) (wd)))) = ((@sublist Z) (0) (lo) (old_wd)))
.

Definition merge_constraints_entail_wit_2_2_split_goal_4 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) (0) (lo) (((@replace_Znth Z) (((i + j ) - middle )) ((Znth j p 0)) (wp)))) = ((@sublist Z) (0) (lo) (old_wp)))
.

Definition merge_constraints_entail_wit_2_2_split_goal_5 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (MergedPrefix p d ((@replace_Znth Z) (((i + j ) - middle )) ((Znth j p 0)) (wp)) ((@replace_Znth Z) (((i + j ) - middle )) ((Znth j d 0)) (wd)) lo middle hi i (j + 1 ) (((i + j ) - middle ) + 1 ) )
.

Definition merge_constraints_entail_wit_2_2_split_goal_6 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (ParallelConstraintArrays size ((@replace_Znth Z) (((i + j ) - middle )) ((Znth j p 0)) (wp)) ((@replace_Znth Z) (((i + j ) - middle )) ((Znth j d 0)) (wd)) )
.

Definition merge_constraints_entail_wit_3_1 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (k = ((i + j ) - middle ))) (PreH12 : (lo <= k)) (PreH13 : (k <= hi)) (PreH14 : (ParallelConstraintArrays size p d )) (PreH15 : (ParallelConstraintArrays size wp wd )) (PreH16 : (ParallelConstraintArrays size old_wp old_wd )) (PreH17 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH18 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH19 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH20 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH21 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH22 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH23 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  (EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (j = hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp_2)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd_2)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 ))
  ||
  (EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (i = middle) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp_2)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd_2)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 ))
.

Definition merge_constraints_entail_wit_3_2 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= hi)) (PreH2 : (i < middle)) (PreH3 : (0 <= lo)) (PreH4 : (lo <= middle)) (PreH5 : (middle <= hi)) (PreH6 : (hi <= size)) (PreH7 : (size <= 100000)) (PreH8 : (lo <= i)) (PreH9 : (i <= middle)) (PreH10 : (middle <= j)) (PreH11 : (j <= hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (j = hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp_2)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd_2)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 )
.

Definition merge_constraints_entail_wit_4 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth i d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
|--
  (EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (j = hi) ”
  &&  “ ((k + 1 ) = (((i + 1 ) + j ) - middle )) ”
  &&  “ (lo <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi (i + 1 ) j (k + 1 ) ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wp_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wp))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wd_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 ))
  ||
  (EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ ((i + 1 ) = middle) ”
  &&  “ ((k + 1 ) = (((i + 1 ) + j ) - middle )) ”
  &&  “ (lo <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi (i + 1 ) j (k + 1 ) ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wp_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wp))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wd_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 ))
.

Definition merge_constraints_entail_wit_5_1 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (i = middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = j) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp_2)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd_2)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 )
.

Definition merge_constraints_entail_wit_5_2 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i >= middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (i = middle)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (i = middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = j) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp_2)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd_2)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 )
.

Definition merge_constraints_entail_wit_6 :=
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_values size ((@replace_Znth Z) (k) ((Znth j d 0)) (wd)) )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
|--
  EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (i = middle) ”
  &&  “ (middle <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= hi) ”
  &&  “ ((k + 1 ) = (j + 1 )) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp_2 wd_2 lo middle hi i (j + 1 ) (k + 1 ) ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wp_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wp))) ”
  &&  “ (((@sublist Z) ((k + 1 )) (size) (wd_2)) = ((@sublist Z) ((k + 1 )) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 )
) \/
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  TT && emp 
|--
  “ (((@sublist Z) ((j + 1 )) (size) (((@replace_Znth Z) (j) ((Znth j d 0)) (wd)))) = ((@sublist Z) ((j + 1 )) (size) (old_wd))) ”
  &&  “ (((@sublist Z) ((j + 1 )) (size) (((@replace_Znth Z) (j) ((Znth j p 0)) (wp)))) = ((@sublist Z) ((j + 1 )) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (((@replace_Znth Z) (j) ((Znth j d 0)) (wd)))) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (0) (lo) (((@replace_Znth Z) (j) ((Znth j p 0)) (wp)))) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (MergedPrefix p d ((@replace_Znth Z) (j) ((Znth j p 0)) (wp)) ((@replace_Znth Z) (j) ((Znth j d 0)) (wd)) lo middle hi middle (j + 1 ) (j + 1 ) ) ”
  &&  “ (ParallelConstraintArrays size ((@replace_Znth Z) (j) ((Znth j p 0)) (wp)) ((@replace_Znth Z) (j) ((Znth j d 0)) (wd)) ) ”
  &&  emp
).

Definition merge_constraints_entail_wit_6_split_goal_1 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) ((j + 1 )) (size) (((@replace_Znth Z) (j) ((Znth j d 0)) (wd)))) = ((@sublist Z) ((j + 1 )) (size) (old_wd)))
.

Definition merge_constraints_entail_wit_6_split_goal_2 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) ((j + 1 )) (size) (((@replace_Znth Z) (j) ((Znth j p 0)) (wp)))) = ((@sublist Z) ((j + 1 )) (size) (old_wp)))
.

Definition merge_constraints_entail_wit_6_split_goal_3 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) (0) (lo) (((@replace_Znth Z) (j) ((Znth j d 0)) (wd)))) = ((@sublist Z) (0) (lo) (old_wd)))
.

Definition merge_constraints_entail_wit_6_split_goal_4 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) (0) (lo) (((@replace_Znth Z) (j) ((Znth j p 0)) (wp)))) = ((@sublist Z) (0) (lo) (old_wp)))
.

Definition merge_constraints_entail_wit_6_split_goal_5 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (MergedPrefix p d ((@replace_Znth Z) (j) ((Znth j p 0)) (wp)) ((@replace_Znth Z) (j) ((Znth j d 0)) (wd)) lo middle hi middle (j + 1 ) (j + 1 ) )
.

Definition merge_constraints_entail_wit_6_split_goal_6 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (ParallelConstraintArrays size ((@replace_Znth Z) (j) ((Znth j p 0)) (wp)) ((@replace_Znth Z) (j) ((Znth j d 0)) (wd)) )
.

Definition merge_constraints_return_wit_1 :=
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  EX (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (lo) (hi) (p))) (((@sublist Z) (lo) (hi) (d)))) ((@combine Z Z) (((@sublist Z) (lo) (hi) (wp_2))) (((@sublist Z) (lo) (hi) (wd_2)))) ) ”
  &&  “ (increasing ((@sublist Z) (lo) (hi) (wp_2)) ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp_2)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd_2)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (hi) (size) (wp_2)) = ((@sublist Z) (hi) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (hi) (size) (wd_2)) = ((@sublist Z) (hi) (size) (old_wd))) ”
  &&  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp_2 )
  **  (IntArray.full work_values size wd_2 )
) \/
(
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  TT && emp 
|--
  “ (((@sublist Z) (hi) (size) (wd)) = ((@sublist Z) (hi) (size) (old_wd))) ”
  &&  “ (((@sublist Z) (hi) (size) (wp)) = ((@sublist Z) (hi) (size) (old_wp))) ”
  &&  “ (increasing ((@sublist Z) (lo) (hi) (wp)) ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (lo) (hi) (p))) (((@sublist Z) (lo) (hi) (d)))) ((@combine Z Z) (((@sublist Z) (lo) (hi) (wp))) (((@sublist Z) (lo) (hi) (wd)))) ) ”
  &&  emp
).

Definition merge_constraints_return_wit_1_split_goal_1 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) (hi) (size) (wd)) = ((@sublist Z) (hi) (size) (old_wd)))
.

Definition merge_constraints_return_wit_1_split_goal_2 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (((@sublist Z) (hi) (size) (wp)) = ((@sublist Z) (hi) (size) (old_wp)))
.

Definition merge_constraints_return_wit_1_split_goal_3 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (increasing ((@sublist Z) (lo) (hi) (wp)) )
.

Definition merge_constraints_return_wit_1_split_goal_4 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (lo) (hi) (p))) (((@sublist Z) (lo) (hi) (d)))) ((@combine Z Z) (((@sublist Z) (lo) (hi) (wp))) (((@sublist Z) (lo) (hi) (wd)))) )
.

Definition merge_constraints_partial_solve_wit_1 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (i < middle)) (PreH3 : (0 <= lo)) (PreH4 : (lo <= middle)) (PreH5 : (middle <= hi)) (PreH6 : (hi <= size)) (PreH7 : (size <= 100000)) (PreH8 : (lo <= i)) (PreH9 : (i <= middle)) (PreH10 : (middle <= j)) (PreH11 : (j <= hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((positions + (i * sizeof(INT)))) # Int  |-> (Znth i p 0))
  **  (IntArray.missing_i positions i 0 size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_2 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (i < middle)) (PreH3 : (0 <= lo)) (PreH4 : (lo <= middle)) (PreH5 : (middle <= hi)) (PreH6 : (hi <= size)) (PreH7 : (size <= 100000)) (PreH8 : (lo <= i)) (PreH9 : (i <= middle)) (PreH10 : (middle <= j)) (PreH11 : (j <= hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((positions + (j * sizeof(INT)))) # Int  |-> (Znth j p 0))
  **  (IntArray.missing_i positions j 0 size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_3 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ ((Znth i p 0) <= (Znth j p 0)) ”
  &&  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((positions + (i * sizeof(INT)))) # Int  |-> (Znth i p 0))
  **  (IntArray.missing_i positions i 0 size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_4 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ ((Znth i p 0) <= (Znth j p 0)) ”
  &&  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((work_positions + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_positions k 0 size wp )
  **  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_5 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_values size wd )
|--
  “ ((Znth i p 0) <= (Znth j p 0)) ”
  &&  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((values + (i * sizeof(INT)))) # Int  |-> (Znth i d 0))
  **  (IntArray.missing_i values i 0 size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_6 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) <= (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full work_values size wd )
|--
  “ ((Znth i p 0) <= (Znth j p 0)) ”
  &&  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((work_values + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_values k 0 size wd )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
.

Definition merge_constraints_partial_solve_wit_7 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ ((Znth i p 0) > (Znth j p 0)) ”
  &&  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((positions + (j * sizeof(INT)))) # Int  |-> (Znth j p 0))
  **  (IntArray.missing_i positions j 0 size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_8 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ ((Znth i p 0) > (Znth j p 0)) ”
  &&  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((work_positions + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_positions k 0 size wp )
  **  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_9 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_values size wd )
|--
  “ ((Znth i p 0) > (Znth j p 0)) ”
  &&  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((values + (j * sizeof(INT)))) # Int  |-> (Znth j d 0))
  **  (IntArray.missing_i values j 0 size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_10 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : ((Znth i p 0) > (Znth j p 0))) (PreH2 : (j < hi)) (PreH3 : (i < middle)) (PreH4 : (0 <= lo)) (PreH5 : (lo <= middle)) (PreH6 : (middle <= hi)) (PreH7 : (hi <= size)) (PreH8 : (size <= 100000)) (PreH9 : (lo <= i)) (PreH10 : (i <= middle)) (PreH11 : (middle <= j)) (PreH12 : (j <= hi)) (PreH13 : (k = ((i + j ) - middle ))) (PreH14 : (lo <= k)) (PreH15 : (k <= hi)) (PreH16 : (ParallelConstraintArrays size p d )) (PreH17 : (ParallelConstraintArrays size wp wd )) (PreH18 : (ParallelConstraintArrays size old_wp old_wd )) (PreH19 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH20 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH21 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH22 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH23 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH24 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH25 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full work_values size wd )
|--
  “ ((Znth i p 0) > (Znth j p 0)) ”
  &&  “ (j < hi) ”
  &&  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((work_values + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_values k 0 size wd )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
.

Definition merge_constraints_partial_solve_wit_11 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (j = hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((positions + (i * sizeof(INT)))) # Int  |-> (Znth i p 0))
  **  (IntArray.missing_i positions i 0 size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_12 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (j = hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((work_positions + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_positions k 0 size wp )
  **  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_13 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_values size wd )
|--
  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (j = hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((values + (i * sizeof(INT)))) # Int  |-> (Znth i d 0))
  **  (IntArray.missing_i values i 0 size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_14 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (i < middle)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (lo <= i)) (PreH8 : (i <= middle)) (PreH9 : (middle <= j)) (PreH10 : (j <= hi)) (PreH11 : (j = hi)) (PreH12 : (k = ((i + j ) - middle ))) (PreH13 : (lo <= k)) (PreH14 : (k <= hi)) (PreH15 : (ParallelConstraintArrays size p d )) (PreH16 : (ParallelConstraintArrays size wp wd )) (PreH17 : (ParallelConstraintArrays size old_wp old_wd )) (PreH18 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH19 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH20 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH21 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH22 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH23 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH24 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full work_values size wd )
|--
  “ (i < middle) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (j = hi) ”
  &&  “ (k = ((i + j ) - middle )) ”
  &&  “ (lo <= k) ”
  &&  “ (k <= hi) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((work_values + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_values k 0 size wd )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth i p 0)) (wp)) )
  **  (IntArray.full positions size p )
.

Definition merge_constraints_partial_solve_wit_15 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ (j < hi) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (i = middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = j) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((positions + (j * sizeof(INT)))) # Int  |-> (Znth j p 0))
  **  (IntArray.missing_i positions j 0 size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_16 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size wp )
  **  (IntArray.full work_values size wd )
|--
  “ (j < hi) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (i = middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = j) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((work_positions + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_positions k 0 size wp )
  **  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_17 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full values size d )
  **  (IntArray.full work_values size wd )
|--
  “ (j < hi) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (i = middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = j) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((values + (j * sizeof(INT)))) # Int  |-> (Znth j d 0))
  **  (IntArray.missing_i values j 0 size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full work_values size wd )
.

Definition merge_constraints_partial_solve_wit_18 :=
forall (size: Z) (p: (@list Z)) (d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (lo: Z) (middle: Z) (hi: Z) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (j: Z) (k: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= lo)) (PreH3 : (lo <= middle)) (PreH4 : (middle <= hi)) (PreH5 : (hi <= size)) (PreH6 : (size <= 100000)) (PreH7 : (i = middle)) (PreH8 : (middle <= j)) (PreH9 : (j <= hi)) (PreH10 : (k = j)) (PreH11 : (ParallelConstraintArrays size p d )) (PreH12 : (ParallelConstraintArrays size wp wd )) (PreH13 : (ParallelConstraintArrays size old_wp old_wd )) (PreH14 : (increasing ((@sublist Z) (lo) (middle) (p)) )) (PreH15 : (increasing ((@sublist Z) (middle) (hi) (p)) )) (PreH16 : (MergedPrefix p d wp wd lo middle hi i j k )) (PreH17 : (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp)))) (PreH18 : (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd)))) (PreH19 : (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp)))) (PreH20 : (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd)))),
  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
  **  (IntArray.full work_values size wd )
|--
  “ (j < hi) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= middle) ”
  &&  “ (middle <= hi) ”
  &&  “ (hi <= size) ”
  &&  “ (size <= 100000) ”
  &&  “ (i = middle) ”
  &&  “ (middle <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (k = j) ”
  &&  “ (ParallelConstraintArrays size p d ) ”
  &&  “ (ParallelConstraintArrays size wp wd ) ”
  &&  “ (ParallelConstraintArrays size old_wp old_wd ) ”
  &&  “ (increasing ((@sublist Z) (lo) (middle) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (hi) (p)) ) ”
  &&  “ (MergedPrefix p d wp wd lo middle hi i j k ) ”
  &&  “ (((@sublist Z) (0) (lo) (wp)) = ((@sublist Z) (0) (lo) (old_wp))) ”
  &&  “ (((@sublist Z) (0) (lo) (wd)) = ((@sublist Z) (0) (lo) (old_wd))) ”
  &&  “ (((@sublist Z) (k) (size) (wp)) = ((@sublist Z) (k) (size) (old_wp))) ”
  &&  “ (((@sublist Z) (k) (size) (wd)) = ((@sublist Z) (k) (size) (old_wd))) ”
  &&  (((work_values + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work_values k 0 size wd )
  **  (IntArray.full values size d )
  **  (IntArray.full work_positions size ((@replace_Znth Z) (k) ((Znth j p 0)) (wp)) )
  **  (IntArray.full positions size p )
.

(*----- Function sort_constraints -----*)

Definition sort_constraints_safety_wit_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 100000)) (PreH3 : (ParallelConstraintArrays m old_p old_d )) (PreH4 : (ParallelConstraintArrays m old_wp old_wd )),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  (IntArray.full positions m old_p )
  **  (IntArray.full values m old_d )
  **  (IntArray.full work_positions m old_wp )
  **  (IntArray.full work_values m old_wd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_constraints_safety_wit_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z)  (PreH1 : (width < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width <= 200000)) (PreH6 : (ParallelConstraintArrays m old_p old_d )) (PreH7 : (ParallelConstraintArrays m p d )) (PreH8 : (ParallelConstraintArrays m wp wd )) (PreH9 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH10 : (SortedBlocks p width m )),
  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_constraints_safety_wit_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z)  (PreH1 : (left < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (SortedBlocks p width m )) (PreH14 : (SortedBlocks wp (2 * width ) left )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ False ”
.

Definition sort_constraints_safety_wit_4 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (0 <= block)) (PreH9 : (left = (block * (2 * width ) ))) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (SortedBlocks p width m )) (PreH15 : (SortedBlocks wp (2 * width ) left )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((left + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + width )) ”
.

Definition sort_constraints_safety_wit_5 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : ((left + width ) > m)) (PreH2 : (left < m)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= width)) (PreH6 : (width < m)) (PreH7 : (0 <= left)) (PreH8 : (left <= m)) (PreH9 : (0 <= block)) (PreH10 : (left = (block * (2 * width ) ))) (PreH11 : (ParallelConstraintArrays m old_p old_d )) (PreH12 : (ParallelConstraintArrays m p d )) (PreH13 : (ParallelConstraintArrays m wp wd )) (PreH14 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH15 : (SortedBlocks p width m )) (PreH16 : (SortedBlocks wp (2 * width ) left )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> m)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((m + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + width )) ”
.

Definition sort_constraints_safety_wit_6 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : ((left + width ) <= m)) (PreH2 : (left < m)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (1 <= width)) (PreH6 : (width < m)) (PreH7 : (0 <= left)) (PreH8 : (left <= m)) (PreH9 : (0 <= block)) (PreH10 : (left = (block * (2 * width ) ))) (PreH11 : (ParallelConstraintArrays m old_p old_d )) (PreH12 : (ParallelConstraintArrays m p d )) (PreH13 : (ParallelConstraintArrays m wp wd )) (PreH14 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH15 : (SortedBlocks p width m )) (PreH16 : (SortedBlocks wp (2 * width ) left )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> (left + width ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((left + width ) + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((left + width ) + width )) ”
.

Definition sort_constraints_safety_wit_7 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : ((m + width ) <= m)) (PreH2 : ((left + width ) > m)) (PreH3 : (left < m)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= width)) (PreH7 : (width < m)) (PreH8 : (0 <= left)) (PreH9 : (left <= m)) (PreH10 : (0 <= block)) (PreH11 : (left = (block * (2 * width ) ))) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (SortedBlocks p width m )) (PreH17 : (SortedBlocks wp (2 * width ) left )) (PreH18 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> (m + width ))
  **  ((( &( "middle" ) )) # Int  |-> m)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ False ”
.

Definition sort_constraints_safety_wit_8 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (0 <= block)) (PreH9 : (left = (block * (2 * width ) ))) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (SortedBlocks p width m )) (PreH15 : (SortedBlocks wp (2 * width ) left )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_constraints_safety_wit_9 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (SortedBlocks p width m )) (PreH14 : (SortedBlocks wp (2 * width ) left )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_constraints_safety_wit_10 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (IntArray.full values m ((@replace_Znth Z) (k) ((Znth k wd 0)) (d)) )
  **  (IntArray.full work_values m wd )
  **  (IntArray.full positions m ((@replace_Znth Z) (k) ((Znth k wp 0)) (p)) )
  **  (IntArray.full work_positions m wp )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "left" ) )) # Int  |-> left)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition sort_constraints_safety_wit_11 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (IntArray.full values m ((@replace_Znth Z) (k) ((Znth k wd 0)) (d)) )
  **  (IntArray.full work_values m wd )
  **  (IntArray.full positions m ((@replace_Znth Z) (k) ((Znth k wp 0)) (p)) )
  **  (IntArray.full work_positions m wp )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "left" ) )) # Int  |-> left)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_constraints_safety_wit_12 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((width + width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width + width )) ”
.

Definition sort_constraints_entail_wit_1 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 100000)) (PreH3 : (ParallelConstraintArrays m old_p old_d )) (PreH4 : (ParallelConstraintArrays m old_wp old_wd )),
  (IntArray.full positions m old_p )
  **  (IntArray.full values m old_d )
  **  (IntArray.full work_positions m old_wp )
  **  (IntArray.full work_values m old_wd )
|--
  EX (p: (@list Z))  (d: (@list Z))  (wp: (@list Z))  (wd: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 200000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (SortedBlocks p 1 m ) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (m: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 100000)) (PreH3 : (ParallelConstraintArrays m old_p old_d )) (PreH4 : (ParallelConstraintArrays m old_wp old_wd )),
  TT && emp 
|--
  “ (SortedBlocks old_p 1 m ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (old_p) (old_d)) ) ”
  &&  emp
).

Definition sort_constraints_entail_wit_1_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (m: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 100000)) (PreH3 : (ParallelConstraintArrays m old_p old_d )) (PreH4 : (ParallelConstraintArrays m old_wp old_wd )),
  (SortedBlocks old_p 1 m )
.

Definition sort_constraints_entail_wit_1_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (m: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 100000)) (PreH3 : (ParallelConstraintArrays m old_p old_d )) (PreH4 : (ParallelConstraintArrays m old_wp old_wd )),
  ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (old_p) (old_d)) )
.

Definition sort_constraints_entail_wit_2 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z)  (PreH1 : (width < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width <= 200000)) (PreH6 : (ParallelConstraintArrays m old_p old_d )) (PreH7 : (ParallelConstraintArrays m p d )) (PreH8 : (ParallelConstraintArrays m wp wd )) (PreH9 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH10 : (SortedBlocks p width m )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z))  (block: Z) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= block) ”
  &&  “ (0 = (block * (2 * width ) )) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (SortedBlocks p_2 width m ) ”
  &&  “ (SortedBlocks wp_2 (2 * width ) 0 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (0) (p_2))) (((@sublist Z) (0) (0) (d_2)))) ((@combine Z Z) (((@sublist Z) (0) (0) (wp_2))) (((@sublist Z) (0) (0) (wd_2)))) ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z)  (PreH1 : (width < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width <= 200000)) (PreH6 : (ParallelConstraintArrays m old_p old_d )) (PreH7 : (ParallelConstraintArrays m p d )) (PreH8 : (ParallelConstraintArrays m wp wd )) (PreH9 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH10 : (SortedBlocks p width m )),
  TT && emp 
|--
  EX (block: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= block) ”
  &&  “ (0 = (block * (2 * width ) )) ”
  &&  “ (SortedBlocks wp (2 * width ) 0 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (0) (p))) (((@sublist Z) (0) (0) (d)))) ((@combine Z Z) (((@sublist Z) (0) (0) (wp))) (((@sublist Z) (0) (0) (wd)))) ) ”
  &&  emp
).

Definition sort_constraints_entail_wit_3_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z) (wp_2: (@list Z)) (wd_2: (@list Z))  (PreH1 : (ParallelConstraintArrays m p d )) (PreH2 : (ParallelConstraintArrays m wp_2 wd_2 )) (PreH3 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (left) (m) (p))) (((@sublist Z) (left) (m) (d)))) ((@combine Z Z) (((@sublist Z) (left) (m) (wp_2))) (((@sublist Z) (left) (m) (wd_2)))) )) (PreH4 : (increasing ((@sublist Z) (left) (m) (wp_2)) )) (PreH5 : (((@sublist Z) (0) (left) (wp_2)) = ((@sublist Z) (0) (left) (wp)))) (PreH6 : (((@sublist Z) (0) (left) (wd_2)) = ((@sublist Z) (0) (left) (wd)))) (PreH7 : (((@sublist Z) (m) (m) (wp_2)) = ((@sublist Z) (m) (m) (wp)))) (PreH8 : (((@sublist Z) (m) (m) (wd_2)) = ((@sublist Z) (m) (m) (wd)))) (PreH9 : ((m + width ) > m)) (PreH10 : ((left + width ) > m)) (PreH11 : (left < m)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100000)) (PreH14 : (1 <= width)) (PreH15 : (width < m)) (PreH16 : (0 <= left)) (PreH17 : (left <= m)) (PreH18 : (0 <= block)) (PreH19 : (left = (block * (2 * width ) ))) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m p d )) (PreH22 : (ParallelConstraintArrays m wp wd )) (PreH23 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH24 : (SortedBlocks p width m )) (PreH25 : (SortedBlocks wp (2 * width ) left )) (PreH26 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
|--
  (EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_3: (@list Z))  (wd_3: (@list Z))  (block_2: Z) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= m) ”
  &&  “ (0 <= block_2) ”
  &&  “ (m = (block_2 * (2 * width ) )) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_3 wd_3 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (SortedBlocks p_2 width m ) ”
  &&  “ (SortedBlocks wp_3 (2 * width ) m ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (m) (p_2))) (((@sublist Z) (0) (m) (d_2)))) ((@combine Z Z) (((@sublist Z) (0) (m) (wp_3))) (((@sublist Z) (0) (m) (wd_3)))) ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_3 )
  **  (IntArray.full work_values m wd_3 ))
  ||
  (EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_3: (@list Z))  (wd_3: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= m) ”
  &&  “ (m = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_3 wd_3 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (SortedBlocks p_2 width m ) ”
  &&  “ (SortedBlocks wp_3 (2 * width ) m ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (m) (p_2))) (((@sublist Z) (0) (m) (d_2)))) ((@combine Z Z) (((@sublist Z) (0) (m) (wp_3))) (((@sublist Z) (0) (m) (wd_3)))) ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_3 )
  **  (IntArray.full work_values m wd_3 ))
.

Definition sort_constraints_entail_wit_3_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z) (wp_2: (@list Z)) (wd_2: (@list Z))  (PreH1 : (ParallelConstraintArrays m p d )) (PreH2 : (ParallelConstraintArrays m wp_2 wd_2 )) (PreH3 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (left) (m) (p))) (((@sublist Z) (left) (m) (d)))) ((@combine Z Z) (((@sublist Z) (left) (m) (wp_2))) (((@sublist Z) (left) (m) (wd_2)))) )) (PreH4 : (increasing ((@sublist Z) (left) (m) (wp_2)) )) (PreH5 : (((@sublist Z) (0) (left) (wp_2)) = ((@sublist Z) (0) (left) (wp)))) (PreH6 : (((@sublist Z) (0) (left) (wd_2)) = ((@sublist Z) (0) (left) (wd)))) (PreH7 : (((@sublist Z) (m) (m) (wp_2)) = ((@sublist Z) (m) (m) (wp)))) (PreH8 : (((@sublist Z) (m) (m) (wd_2)) = ((@sublist Z) (m) (m) (wd)))) (PreH9 : (((left + width ) + width ) > m)) (PreH10 : ((left + width ) <= m)) (PreH11 : (left < m)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100000)) (PreH14 : (1 <= width)) (PreH15 : (width < m)) (PreH16 : (0 <= left)) (PreH17 : (left <= m)) (PreH18 : (0 <= block)) (PreH19 : (left = (block * (2 * width ) ))) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m p d )) (PreH22 : (ParallelConstraintArrays m wp wd )) (PreH23 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH24 : (SortedBlocks p width m )) (PreH25 : (SortedBlocks wp (2 * width ) left )) (PreH26 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
|--
  (EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_3: (@list Z))  (wd_3: (@list Z))  (block_2: Z) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= m) ”
  &&  “ (0 <= block_2) ”
  &&  “ (m = (block_2 * (2 * width ) )) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_3 wd_3 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (SortedBlocks p_2 width m ) ”
  &&  “ (SortedBlocks wp_3 (2 * width ) m ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (m) (p_2))) (((@sublist Z) (0) (m) (d_2)))) ((@combine Z Z) (((@sublist Z) (0) (m) (wp_3))) (((@sublist Z) (0) (m) (wd_3)))) ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_3 )
  **  (IntArray.full work_values m wd_3 ))
  ||
  (EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_3: (@list Z))  (wd_3: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= m) ”
  &&  “ (m = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_3 wd_3 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (SortedBlocks p_2 width m ) ”
  &&  “ (SortedBlocks wp_3 (2 * width ) m ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (m) (p_2))) (((@sublist Z) (0) (m) (d_2)))) ((@combine Z Z) (((@sublist Z) (0) (m) (wp_3))) (((@sublist Z) (0) (m) (wd_3)))) ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_3 )
  **  (IntArray.full work_values m wd_3 ))
.

Definition sort_constraints_entail_wit_3_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z) (wp_2: (@list Z)) (wd_2: (@list Z))  (PreH1 : (ParallelConstraintArrays m p d )) (PreH2 : (ParallelConstraintArrays m wp_2 wd_2 )) (PreH3 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (left) (((left + width ) + width )) (p))) (((@sublist Z) (left) (((left + width ) + width )) (d)))) ((@combine Z Z) (((@sublist Z) (left) (((left + width ) + width )) (wp_2))) (((@sublist Z) (left) (((left + width ) + width )) (wd_2)))) )) (PreH4 : (increasing ((@sublist Z) (left) (((left + width ) + width )) (wp_2)) )) (PreH5 : (((@sublist Z) (0) (left) (wp_2)) = ((@sublist Z) (0) (left) (wp)))) (PreH6 : (((@sublist Z) (0) (left) (wd_2)) = ((@sublist Z) (0) (left) (wd)))) (PreH7 : (((@sublist Z) (((left + width ) + width )) (m) (wp_2)) = ((@sublist Z) (((left + width ) + width )) (m) (wp)))) (PreH8 : (((@sublist Z) (((left + width ) + width )) (m) (wd_2)) = ((@sublist Z) (((left + width ) + width )) (m) (wd)))) (PreH9 : (((left + width ) + width ) <= m)) (PreH10 : ((left + width ) <= m)) (PreH11 : (left < m)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100000)) (PreH14 : (1 <= width)) (PreH15 : (width < m)) (PreH16 : (0 <= left)) (PreH17 : (left <= m)) (PreH18 : (0 <= block)) (PreH19 : (left = (block * (2 * width ) ))) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m p d )) (PreH22 : (ParallelConstraintArrays m wp wd )) (PreH23 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH24 : (SortedBlocks p width m )) (PreH25 : (SortedBlocks wp (2 * width ) left )) (PreH26 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
|--
  (EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_3: (@list Z))  (wd_3: (@list Z))  (block_2: Z) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= ((left + width ) + width )) ”
  &&  “ (((left + width ) + width ) <= m) ”
  &&  “ (0 <= block_2) ”
  &&  “ (((left + width ) + width ) = (block_2 * (2 * width ) )) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_3 wd_3 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (SortedBlocks p_2 width m ) ”
  &&  “ (SortedBlocks wp_3 (2 * width ) ((left + width ) + width ) ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (((left + width ) + width )) (p_2))) (((@sublist Z) (0) (((left + width ) + width )) (d_2)))) ((@combine Z Z) (((@sublist Z) (0) (((left + width ) + width )) (wp_3))) (((@sublist Z) (0) (((left + width ) + width )) (wd_3)))) ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_3 )
  **  (IntArray.full work_values m wd_3 ))
  ||
  (EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_3: (@list Z))  (wd_3: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= ((left + width ) + width )) ”
  &&  “ (((left + width ) + width ) <= m) ”
  &&  “ (((left + width ) + width ) = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_3 wd_3 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (SortedBlocks p_2 width m ) ”
  &&  “ (SortedBlocks wp_3 (2 * width ) ((left + width ) + width ) ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (((left + width ) + width )) (p_2))) (((@sublist Z) (0) (((left + width ) + width )) (d_2)))) ((@combine Z Z) (((@sublist Z) (0) (((left + width ) + width )) (wp_3))) (((@sublist Z) (0) (((left + width ) + width )) (wd_3)))) ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_3 )
  **  (IntArray.full work_values m wd_3 ))
.

Definition sort_constraints_entail_wit_4_1 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (0 <= block)) (PreH9 : (left = (block * (2 * width ) ))) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (SortedBlocks p width m )) (PreH15 : (SortedBlocks wp (2 * width ) left )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (left = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp_2) (wd_2)) ) ”
  &&  “ (SortedBlocks wp_2 (2 * width ) m ) ”
  &&  “ (((@sublist Z) (0) (0) (p_2)) = ((@sublist Z) (0) (0) (wp_2))) ”
  &&  “ (((@sublist Z) (0) (0) (d_2)) = ((@sublist Z) (0) (0) (wd_2))) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (0 <= block)) (PreH9 : (left = (block * (2 * width ) ))) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (SortedBlocks p width m )) (PreH15 : (SortedBlocks wp (2 * width ) left )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (d)) = ((@sublist Z) (0) (0) (wd))) ”
  &&  “ (((@sublist Z) (0) (0) (p)) = ((@sublist Z) (0) (0) (wp))) ”
  &&  “ (SortedBlocks wp (2 * width ) m ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) ) ”
  &&  emp
).

Definition sort_constraints_entail_wit_4_1_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (0 <= block)) (PreH9 : (left = (block * (2 * width ) ))) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (SortedBlocks p width m )) (PreH15 : (SortedBlocks wp (2 * width ) left )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (((@sublist Z) (0) (0) (d)) = ((@sublist Z) (0) (0) (wd)))
.

Definition sort_constraints_entail_wit_4_1_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (0 <= block)) (PreH9 : (left = (block * (2 * width ) ))) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (SortedBlocks p width m )) (PreH15 : (SortedBlocks wp (2 * width ) left )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (((@sublist Z) (0) (0) (p)) = ((@sublist Z) (0) (0) (wp)))
.

Definition sort_constraints_entail_wit_4_1_split_goal_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (0 <= block)) (PreH9 : (left = (block * (2 * width ) ))) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (SortedBlocks p width m )) (PreH15 : (SortedBlocks wp (2 * width ) left )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (SortedBlocks wp (2 * width ) m )
.

Definition sort_constraints_entail_wit_4_1_split_goal_4 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (0 <= block)) (PreH9 : (left = (block * (2 * width ) ))) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (SortedBlocks p width m )) (PreH15 : (SortedBlocks wp (2 * width ) left )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )
.

Definition sort_constraints_entail_wit_4_2 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (SortedBlocks p width m )) (PreH14 : (SortedBlocks wp (2 * width ) left )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (left = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp_2) (wd_2)) ) ”
  &&  “ (SortedBlocks wp_2 (2 * width ) m ) ”
  &&  “ (((@sublist Z) (0) (0) (p_2)) = ((@sublist Z) (0) (0) (wp_2))) ”
  &&  “ (((@sublist Z) (0) (0) (d_2)) = ((@sublist Z) (0) (0) (wd_2))) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (SortedBlocks p width m )) (PreH14 : (SortedBlocks wp (2 * width ) left )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (d)) = ((@sublist Z) (0) (0) (wd))) ”
  &&  “ (((@sublist Z) (0) (0) (p)) = ((@sublist Z) (0) (0) (wp))) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) ) ”
  &&  emp
).

Definition sort_constraints_entail_wit_4_2_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (SortedBlocks p width m )) (PreH14 : (SortedBlocks wp (2 * width ) left )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (((@sublist Z) (0) (0) (d)) = ((@sublist Z) (0) (0) (wd)))
.

Definition sort_constraints_entail_wit_4_2_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (SortedBlocks p width m )) (PreH14 : (SortedBlocks wp (2 * width ) left )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (((@sublist Z) (0) (0) (p)) = ((@sublist Z) (0) (0) (wp)))
.

Definition sort_constraints_entail_wit_4_2_split_goal_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z)  (PreH1 : (left >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= left)) (PreH7 : (left <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (SortedBlocks p width m )) (PreH14 : (SortedBlocks wp (2 * width ) left )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )
.

Definition sort_constraints_entail_wit_5 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (IntArray.full values m ((@replace_Znth Z) (k) ((Znth k wd 0)) (d)) )
  **  (IntArray.full work_values m wd )
  **  (IntArray.full positions m ((@replace_Znth Z) (k) ((Znth k wp 0)) (p)) )
  **  (IntArray.full work_positions m wp )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= m) ”
  &&  “ (left = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp_2) (wd_2)) ) ”
  &&  “ (SortedBlocks wp_2 (2 * width ) m ) ”
  &&  “ (((@sublist Z) (0) ((k + 1 )) (p_2)) = ((@sublist Z) (0) ((k + 1 )) (wp_2))) ”
  &&  “ (((@sublist Z) (0) ((k + 1 )) (d_2)) = ((@sublist Z) (0) ((k + 1 )) (wd_2))) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((k + 1 )) (((@replace_Znth Z) (k) ((Znth k wd 0)) (d)))) = ((@sublist Z) (0) ((k + 1 )) (wd))) ”
  &&  “ (((@sublist Z) (0) ((k + 1 )) (((@replace_Znth Z) (k) ((Znth k wp 0)) (p)))) = ((@sublist Z) (0) ((k + 1 )) (wp))) ”
  &&  “ (ParallelConstraintArrays m ((@replace_Znth Z) (k) ((Znth k wp 0)) (p)) ((@replace_Znth Z) (k) ((Znth k wd 0)) (d)) ) ”
  &&  emp
).

Definition sort_constraints_entail_wit_5_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (((@sublist Z) (0) ((k + 1 )) (((@replace_Znth Z) (k) ((Znth k wd 0)) (d)))) = ((@sublist Z) (0) ((k + 1 )) (wd)))
.

Definition sort_constraints_entail_wit_5_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (((@sublist Z) (0) ((k + 1 )) (((@replace_Znth Z) (k) ((Znth k wp 0)) (p)))) = ((@sublist Z) (0) ((k + 1 )) (wp)))
.

Definition sort_constraints_entail_wit_5_split_goal_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (ParallelConstraintArrays m ((@replace_Znth Z) (k) ((Znth k wp 0)) (p)) ((@replace_Znth Z) (k) ((Znth k wd 0)) (d)) )
.

Definition sort_constraints_entail_wit_6 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= (width + width )) ”
  &&  “ ((width + width ) <= 200000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (SortedBlocks p_2 (width + width ) m ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  TT && emp 
|--
  “ (SortedBlocks p (width + width ) m ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  emp
).

Definition sort_constraints_entail_wit_6_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (SortedBlocks p (width + width ) m )
.

Definition sort_constraints_entail_wit_6_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )
.

Definition sort_constraints_return_wit_1 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z)  (PreH1 : (width >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width <= 200000)) (PreH6 : (ParallelConstraintArrays m old_p old_d )) (PreH7 : (ParallelConstraintArrays m p d )) (PreH8 : (ParallelConstraintArrays m wp wd )) (PreH9 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH10 : (SortedBlocks p width m )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (increasing p_2 ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z)  (PreH1 : (width >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width <= 200000)) (PreH6 : (ParallelConstraintArrays m old_p old_d )) (PreH7 : (ParallelConstraintArrays m p d )) (PreH8 : (ParallelConstraintArrays m wp wd )) (PreH9 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH10 : (SortedBlocks p width m )),
  TT && emp 
|--
  “ (increasing p ) ”
  &&  emp
).

Definition sort_constraints_return_wit_1_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z)  (PreH1 : (width >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width <= 200000)) (PreH6 : (ParallelConstraintArrays m old_p old_d )) (PreH7 : (ParallelConstraintArrays m p d )) (PreH8 : (ParallelConstraintArrays m wp wd )) (PreH9 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH10 : (SortedBlocks p width m )),
  (increasing p )
.

Definition sort_constraints_partial_solve_wit_1_pure :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : ((m + width ) > m)) (PreH2 : ((left + width ) > m)) (PreH3 : (left < m)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= width)) (PreH7 : (width < m)) (PreH8 : (0 <= left)) (PreH9 : (left <= m)) (PreH10 : (0 <= block)) (PreH11 : (left = (block * (2 * width ) ))) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (SortedBlocks p width m )) (PreH17 : (SortedBlocks wp (2 * width ) left )) (PreH18 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> m)
  **  ((( &( "middle" ) )) # Int  |-> m)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) (m) (m) (p)) ) ”
  &&  “ (increasing ((@sublist Z) ((block * (2 * width ) )) (m) (p)) ) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left <= INT_MAX)) (PreH2 : (width <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (left >= INT_MIN)) (PreH5 : (width >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : ((m + width ) > m)) (PreH8 : ((left + width ) > m)) (PreH9 : (left < m)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100000)) (PreH12 : (1 <= width)) (PreH13 : (width < m)) (PreH14 : (0 <= left)) (PreH15 : (left <= m)) (PreH16 : (0 <= block)) (PreH17 : (left = (block * (2 * width ) ))) (PreH18 : (ParallelConstraintArrays m old_p old_d )) (PreH19 : (ParallelConstraintArrays m p d )) (PreH20 : (ParallelConstraintArrays m wp wd )) (PreH21 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH22 : (SortedBlocks p width m )) (PreH23 : (SortedBlocks wp (2 * width ) left )) (PreH24 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> m)
  **  ((( &( "middle" ) )) # Int  |-> m)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) ((block * (2 * width ) )) (m) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (m) (m) (p)) ) ”
).

Definition sort_constraints_partial_solve_wit_1_pure_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left <= INT_MAX)) (PreH2 : (width <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (left >= INT_MIN)) (PreH5 : (width >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : ((m + width ) > m)) (PreH8 : ((left + width ) > m)) (PreH9 : (left < m)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100000)) (PreH12 : (1 <= width)) (PreH13 : (width < m)) (PreH14 : (0 <= left)) (PreH15 : (left <= m)) (PreH16 : (0 <= block)) (PreH17 : (left = (block * (2 * width ) ))) (PreH18 : (ParallelConstraintArrays m old_p old_d )) (PreH19 : (ParallelConstraintArrays m p d )) (PreH20 : (ParallelConstraintArrays m wp wd )) (PreH21 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH22 : (SortedBlocks p width m )) (PreH23 : (SortedBlocks wp (2 * width ) left )) (PreH24 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> m)
  **  ((( &( "middle" ) )) # Int  |-> m)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) ((block * (2 * width ) )) (m) (p)) ) ”
.

Definition sort_constraints_partial_solve_wit_1_pure_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left <= INT_MAX)) (PreH2 : (width <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (left >= INT_MIN)) (PreH5 : (width >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : ((m + width ) > m)) (PreH8 : ((left + width ) > m)) (PreH9 : (left < m)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100000)) (PreH12 : (1 <= width)) (PreH13 : (width < m)) (PreH14 : (0 <= left)) (PreH15 : (left <= m)) (PreH16 : (0 <= block)) (PreH17 : (left = (block * (2 * width ) ))) (PreH18 : (ParallelConstraintArrays m old_p old_d )) (PreH19 : (ParallelConstraintArrays m p d )) (PreH20 : (ParallelConstraintArrays m wp wd )) (PreH21 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH22 : (SortedBlocks p width m )) (PreH23 : (SortedBlocks wp (2 * width ) left )) (PreH24 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> m)
  **  ((( &( "middle" ) )) # Int  |-> m)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) (m) (m) (p)) ) ”
.

Definition sort_constraints_partial_solve_wit_1_aux :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : ((m + width ) > m)) (PreH2 : ((left + width ) > m)) (PreH3 : (left < m)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= width)) (PreH7 : (width < m)) (PreH8 : (0 <= left)) (PreH9 : (left <= m)) (PreH10 : (0 <= block)) (PreH11 : (left = (block * (2 * width ) ))) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (SortedBlocks p width m )) (PreH17 : (SortedBlocks wp (2 * width ) left )) (PreH18 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= left) ”
  &&  “ (left <= m) ”
  &&  “ (m <= m) ”
  &&  “ (m <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ (increasing ((@sublist Z) (left) (m) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (m) (m) (p)) ) ”
  &&  “ ((m + width ) > m) ”
  &&  “ ((left + width ) > m) ”
  &&  “ (left < m) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= m) ”
  &&  “ (0 <= block) ”
  &&  “ (left = (block * (2 * width ) )) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (SortedBlocks p width m ) ”
  &&  “ (SortedBlocks wp (2 * width ) left ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) ) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition sort_constraints_partial_solve_wit_1 := sort_constraints_partial_solve_wit_1_pure -> sort_constraints_partial_solve_wit_1_aux.

Definition sort_constraints_partial_solve_wit_2_pure :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (((left + width ) + width ) > m)) (PreH2 : ((left + width ) <= m)) (PreH3 : (left < m)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= width)) (PreH7 : (width < m)) (PreH8 : (0 <= left)) (PreH9 : (left <= m)) (PreH10 : (0 <= block)) (PreH11 : (left = (block * (2 * width ) ))) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (SortedBlocks p width m )) (PreH17 : (SortedBlocks wp (2 * width ) left )) (PreH18 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> m)
  **  ((( &( "middle" ) )) # Int  |-> (left + width ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) (((block * (2 * width ) ) + width )) (m) (p)) ) ”
  &&  “ (increasing ((@sublist Z) ((block * (2 * width ) )) (((block * (2 * width ) ) + width )) (p)) ) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left <= INT_MAX)) (PreH2 : (width <= INT_MAX)) (PreH3 : ((left + width ) <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (left >= INT_MIN)) (PreH6 : (width >= INT_MIN)) (PreH7 : ((left + width ) >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (((left + width ) + width ) > m)) (PreH10 : ((left + width ) <= m)) (PreH11 : (left < m)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100000)) (PreH14 : (1 <= width)) (PreH15 : (width < m)) (PreH16 : (0 <= left)) (PreH17 : (left <= m)) (PreH18 : (0 <= block)) (PreH19 : (left = (block * (2 * width ) ))) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m p d )) (PreH22 : (ParallelConstraintArrays m wp wd )) (PreH23 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH24 : (SortedBlocks p width m )) (PreH25 : (SortedBlocks wp (2 * width ) left )) (PreH26 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> m)
  **  ((( &( "middle" ) )) # Int  |-> (left + width ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) ((block * (2 * width ) )) (((block * (2 * width ) ) + width )) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (((block * (2 * width ) ) + width )) (m) (p)) ) ”
).

Definition sort_constraints_partial_solve_wit_2_pure_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left <= INT_MAX)) (PreH2 : (width <= INT_MAX)) (PreH3 : ((left + width ) <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (left >= INT_MIN)) (PreH6 : (width >= INT_MIN)) (PreH7 : ((left + width ) >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (((left + width ) + width ) > m)) (PreH10 : ((left + width ) <= m)) (PreH11 : (left < m)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100000)) (PreH14 : (1 <= width)) (PreH15 : (width < m)) (PreH16 : (0 <= left)) (PreH17 : (left <= m)) (PreH18 : (0 <= block)) (PreH19 : (left = (block * (2 * width ) ))) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m p d )) (PreH22 : (ParallelConstraintArrays m wp wd )) (PreH23 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH24 : (SortedBlocks p width m )) (PreH25 : (SortedBlocks wp (2 * width ) left )) (PreH26 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> m)
  **  ((( &( "middle" ) )) # Int  |-> (left + width ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) ((block * (2 * width ) )) (((block * (2 * width ) ) + width )) (p)) ) ”
.

Definition sort_constraints_partial_solve_wit_2_pure_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left <= INT_MAX)) (PreH2 : (width <= INT_MAX)) (PreH3 : ((left + width ) <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (left >= INT_MIN)) (PreH6 : (width >= INT_MIN)) (PreH7 : ((left + width ) >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (((left + width ) + width ) > m)) (PreH10 : ((left + width ) <= m)) (PreH11 : (left < m)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100000)) (PreH14 : (1 <= width)) (PreH15 : (width < m)) (PreH16 : (0 <= left)) (PreH17 : (left <= m)) (PreH18 : (0 <= block)) (PreH19 : (left = (block * (2 * width ) ))) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m p d )) (PreH22 : (ParallelConstraintArrays m wp wd )) (PreH23 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH24 : (SortedBlocks p width m )) (PreH25 : (SortedBlocks wp (2 * width ) left )) (PreH26 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> m)
  **  ((( &( "middle" ) )) # Int  |-> (left + width ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) (((block * (2 * width ) ) + width )) (m) (p)) ) ”
.

Definition sort_constraints_partial_solve_wit_2_aux :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (((left + width ) + width ) > m)) (PreH2 : ((left + width ) <= m)) (PreH3 : (left < m)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= width)) (PreH7 : (width < m)) (PreH8 : (0 <= left)) (PreH9 : (left <= m)) (PreH10 : (0 <= block)) (PreH11 : (left = (block * (2 * width ) ))) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (SortedBlocks p width m )) (PreH17 : (SortedBlocks wp (2 * width ) left )) (PreH18 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= left) ”
  &&  “ (left <= (left + width )) ”
  &&  “ ((left + width ) <= m) ”
  &&  “ (m <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ (increasing ((@sublist Z) (left) ((left + width )) (p)) ) ”
  &&  “ (increasing ((@sublist Z) ((left + width )) (m) (p)) ) ”
  &&  “ (((left + width ) + width ) > m) ”
  &&  “ ((left + width ) <= m) ”
  &&  “ (left < m) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= m) ”
  &&  “ (0 <= block) ”
  &&  “ (left = (block * (2 * width ) )) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (SortedBlocks p width m ) ”
  &&  “ (SortedBlocks wp (2 * width ) left ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) ) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition sort_constraints_partial_solve_wit_2 := sort_constraints_partial_solve_wit_2_pure -> sort_constraints_partial_solve_wit_2_aux.

Definition sort_constraints_partial_solve_wit_3_pure :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (((left + width ) + width ) <= m)) (PreH2 : ((left + width ) <= m)) (PreH3 : (left < m)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= width)) (PreH7 : (width < m)) (PreH8 : (0 <= left)) (PreH9 : (left <= m)) (PreH10 : (0 <= block)) (PreH11 : (left = (block * (2 * width ) ))) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (SortedBlocks p width m )) (PreH17 : (SortedBlocks wp (2 * width ) left )) (PreH18 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> ((left + width ) + width ))
  **  ((( &( "middle" ) )) # Int  |-> (left + width ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) (((block * (2 * width ) ) + width )) ((((block * (2 * width ) ) + width ) + width )) (p)) ) ”
  &&  “ (increasing ((@sublist Z) ((block * (2 * width ) )) (((block * (2 * width ) ) + width )) (p)) ) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left <= INT_MAX)) (PreH2 : (width <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : ((left + width ) <= INT_MAX)) (PreH5 : (((left + width ) + width ) <= INT_MAX)) (PreH6 : (left >= INT_MIN)) (PreH7 : (width >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : ((left + width ) >= INT_MIN)) (PreH10 : (((left + width ) + width ) >= INT_MIN)) (PreH11 : (((left + width ) + width ) <= m)) (PreH12 : ((left + width ) <= m)) (PreH13 : (left < m)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (1 <= width)) (PreH17 : (width < m)) (PreH18 : (0 <= left)) (PreH19 : (left <= m)) (PreH20 : (0 <= block)) (PreH21 : (left = (block * (2 * width ) ))) (PreH22 : (ParallelConstraintArrays m old_p old_d )) (PreH23 : (ParallelConstraintArrays m p d )) (PreH24 : (ParallelConstraintArrays m wp wd )) (PreH25 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH26 : (SortedBlocks p width m )) (PreH27 : (SortedBlocks wp (2 * width ) left )) (PreH28 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> ((left + width ) + width ))
  **  ((( &( "middle" ) )) # Int  |-> (left + width ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) ((block * (2 * width ) )) (((block * (2 * width ) ) + width )) (p)) ) ”
  &&  “ (increasing ((@sublist Z) (((block * (2 * width ) ) + width )) ((((block * (2 * width ) ) + width ) + width )) (p)) ) ”
).

Definition sort_constraints_partial_solve_wit_3_pure_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left <= INT_MAX)) (PreH2 : (width <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : ((left + width ) <= INT_MAX)) (PreH5 : (((left + width ) + width ) <= INT_MAX)) (PreH6 : (left >= INT_MIN)) (PreH7 : (width >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : ((left + width ) >= INT_MIN)) (PreH10 : (((left + width ) + width ) >= INT_MIN)) (PreH11 : (((left + width ) + width ) <= m)) (PreH12 : ((left + width ) <= m)) (PreH13 : (left < m)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (1 <= width)) (PreH17 : (width < m)) (PreH18 : (0 <= left)) (PreH19 : (left <= m)) (PreH20 : (0 <= block)) (PreH21 : (left = (block * (2 * width ) ))) (PreH22 : (ParallelConstraintArrays m old_p old_d )) (PreH23 : (ParallelConstraintArrays m p d )) (PreH24 : (ParallelConstraintArrays m wp wd )) (PreH25 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH26 : (SortedBlocks p width m )) (PreH27 : (SortedBlocks wp (2 * width ) left )) (PreH28 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> ((left + width ) + width ))
  **  ((( &( "middle" ) )) # Int  |-> (left + width ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) ((block * (2 * width ) )) (((block * (2 * width ) ) + width )) (p)) ) ”
.

Definition sort_constraints_partial_solve_wit_3_pure_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (left <= INT_MAX)) (PreH2 : (width <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : ((left + width ) <= INT_MAX)) (PreH5 : (((left + width ) + width ) <= INT_MAX)) (PreH6 : (left >= INT_MIN)) (PreH7 : (width >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : ((left + width ) >= INT_MIN)) (PreH10 : (((left + width ) + width ) >= INT_MIN)) (PreH11 : (((left + width ) + width ) <= m)) (PreH12 : ((left + width ) <= m)) (PreH13 : (left < m)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100000)) (PreH16 : (1 <= width)) (PreH17 : (width < m)) (PreH18 : (0 <= left)) (PreH19 : (left <= m)) (PreH20 : (0 <= block)) (PreH21 : (left = (block * (2 * width ) ))) (PreH22 : (ParallelConstraintArrays m old_p old_d )) (PreH23 : (ParallelConstraintArrays m p d )) (PreH24 : (ParallelConstraintArrays m wp wd )) (PreH25 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH26 : (SortedBlocks p width m )) (PreH27 : (SortedBlocks wp (2 * width ) left )) (PreH28 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  ((( &( "right" ) )) # Int  |-> ((left + width ) + width ))
  **  ((( &( "middle" ) )) # Int  |-> (left + width ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (increasing ((@sublist Z) (((block * (2 * width ) ) + width )) ((((block * (2 * width ) ) + width ) + width )) (p)) ) ”
.

Definition sort_constraints_partial_solve_wit_3_aux :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (left: Z) (block: Z)  (PreH1 : (((left + width ) + width ) <= m)) (PreH2 : ((left + width ) <= m)) (PreH3 : (left < m)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (1 <= width)) (PreH7 : (width < m)) (PreH8 : (0 <= left)) (PreH9 : (left <= m)) (PreH10 : (0 <= block)) (PreH11 : (left = (block * (2 * width ) ))) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (SortedBlocks p width m )) (PreH17 : (SortedBlocks wp (2 * width ) left )) (PreH18 : ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) )),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= left) ”
  &&  “ (left <= (left + width )) ”
  &&  “ ((left + width ) <= ((left + width ) + width )) ”
  &&  “ (((left + width ) + width ) <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ (increasing ((@sublist Z) (left) ((left + width )) (p)) ) ”
  &&  “ (increasing ((@sublist Z) ((left + width )) (((left + width ) + width )) (p)) ) ”
  &&  “ (((left + width ) + width ) <= m) ”
  &&  “ ((left + width ) <= m) ”
  &&  “ (left < m) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= m) ”
  &&  “ (0 <= block) ”
  &&  “ (left = (block * (2 * width ) )) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (SortedBlocks p width m ) ”
  &&  “ (SortedBlocks wp (2 * width ) left ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (((@sublist Z) (0) (left) (p))) (((@sublist Z) (0) (left) (d)))) ((@combine Z Z) (((@sublist Z) (0) (left) (wp))) (((@sublist Z) (0) (left) (wd)))) ) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition sort_constraints_partial_solve_wit_3 := sort_constraints_partial_solve_wit_3_pure -> sort_constraints_partial_solve_wit_3_aux.

Definition sort_constraints_partial_solve_wit_4 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (k < m) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= m) ”
  &&  “ (left = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) ) ”
  &&  “ (SortedBlocks wp (2 * width ) m ) ”
  &&  “ (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp))) ”
  &&  “ (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd))) ”
  &&  (((work_positions + (k * sizeof(INT)))) # Int  |-> (Znth k wp 0))
  **  (IntArray.missing_i work_positions k 0 m wp )
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_values m wd )
.

Definition sort_constraints_partial_solve_wit_5 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (IntArray.full work_positions m wp )
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_values m wd )
|--
  “ (k < m) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= m) ”
  &&  “ (left = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) ) ”
  &&  “ (SortedBlocks wp (2 * width ) m ) ”
  &&  “ (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp))) ”
  &&  “ (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd))) ”
  &&  (((positions + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i positions k 0 m p )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full values m d )
  **  (IntArray.full work_values m wd )
.

Definition sort_constraints_partial_solve_wit_6 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (IntArray.full positions m ((@replace_Znth Z) (k) ((Znth k wp 0)) (p)) )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full values m d )
  **  (IntArray.full work_values m wd )
|--
  “ (k < m) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= m) ”
  &&  “ (left = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) ) ”
  &&  “ (SortedBlocks wp (2 * width ) m ) ”
  &&  “ (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp))) ”
  &&  “ (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd))) ”
  &&  (((work_values + (k * sizeof(INT)))) # Int  |-> (Znth k wd 0))
  **  (IntArray.missing_i work_values k 0 m wd )
  **  (IntArray.full positions m ((@replace_Znth Z) (k) ((Znth k wp 0)) (p)) )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full values m d )
.

Definition sort_constraints_partial_solve_wit_7 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (m: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (width: Z) (k: Z) (left: Z)  (PreH1 : (k < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 100000)) (PreH4 : (1 <= width)) (PreH5 : (width < m)) (PreH6 : (0 <= k)) (PreH7 : (k <= m)) (PreH8 : (left = m)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) )) (PreH13 : (SortedBlocks wp (2 * width ) m )) (PreH14 : (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp)))) (PreH15 : (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd)))),
  (IntArray.full work_values m wd )
  **  (IntArray.full positions m ((@replace_Znth Z) (k) ((Znth k wp 0)) (p)) )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full values m d )
|--
  “ (k < m) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (1 <= width) ”
  &&  “ (width < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= m) ”
  &&  “ (left = m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (wp) (wd)) ) ”
  &&  “ (SortedBlocks wp (2 * width ) m ) ”
  &&  “ (((@sublist Z) (0) (k) (p)) = ((@sublist Z) (0) (k) (wp))) ”
  &&  “ (((@sublist Z) (0) (k) (d)) = ((@sublist Z) (0) (k) (wd))) ”
  &&  (((values + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i values k 0 m d )
  **  (IntArray.full work_values m wd )
  **  (IntArray.full positions m ((@replace_Znth Z) (k) ((Znth k wp 0)) (p)) )
  **  (IntArray.full work_positions m wp )
.

(*----- Function count_assignments -----*)

Definition count_assignments_safety_wit_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  ((( &( "square" ) )) # Int64  |->_)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (((v * v ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition count_assignments_safety_wit_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  ((( &( "square" ) )) # Int64  |->_)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ ((v * v ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (v * v )) ”
.

Definition count_assignments_safety_wit_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  ((( &( "square" ) )) # Int64  |->_)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition count_assignments_safety_wit_4 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (((Znth 0 p 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 p 0) - 1 )) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (((Znth 0 p 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 p 0) - 1 )) ”
).

Definition count_assignments_safety_wit_4_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (((Znth 0 p 0) - 1 ) <= INT_MAX) ”
.

Definition count_assignments_safety_wit_4_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ ((INT_MIN) <= ((Znth 0 p 0) - 1 )) ”
.

Definition count_assignments_safety_wit_5 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_assignments_safety_wit_6 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_assignments_safety_wit_7 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  ((( &( "previous" ) )) # Int  |->_)
  **  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |-> retval)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_assignments_safety_wit_8 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  ((( &( "value" ) )) # Int  |->_)
  **  (IntArray.full positions m p )
  **  ((( &( "previous" ) )) # Int  |-> (Znth 0 p 0))
  **  ((( &( "answer" ) )) # Int64  |-> retval)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_assignments_safety_wit_9 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full values m d )
  **  ((( &( "value" ) )) # Int  |-> (Znth 0 d 0))
  **  (IntArray.full positions m p )
  **  ((( &( "previous" ) )) # Int  |-> (Znth 0 p 0))
  **  ((( &( "answer" ) )) # Int64  |-> retval)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_assignments_safety_wit_10 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (2 <= v)) (PreH7 : (v <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= m)) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (increasing p )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH16 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH17 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH18 : (1 <= previous)) (PreH19 : (previous <= n)) (PreH20 : (1 <= value)) (PreH21 : (value <= v)) (PreH22 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH23 : (0 <= square)) (PreH24 : (square < 1000000007)) (PreH25 : (0 <= answer)) (PreH26 : (answer < 1000000007)) (PreH27 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH28 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((Znth i p 0) - previous ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i p 0) - previous )) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (2 <= v)) (PreH7 : (v <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= m)) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (increasing p )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH16 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH17 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH18 : (1 <= previous)) (PreH19 : (previous <= n)) (PreH20 : (1 <= value)) (PreH21 : (value <= v)) (PreH22 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH23 : (0 <= square)) (PreH24 : (square < 1000000007)) (PreH25 : (0 <= answer)) (PreH26 : (answer < 1000000007)) (PreH27 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH28 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((Znth i p 0) - previous ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i p 0) - previous )) ”
).

Definition count_assignments_safety_wit_10_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (2 <= v)) (PreH7 : (v <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= m)) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (increasing p )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH16 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH17 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH18 : (1 <= previous)) (PreH19 : (previous <= n)) (PreH20 : (1 <= value)) (PreH21 : (value <= v)) (PreH22 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH23 : (0 <= square)) (PreH24 : (square < 1000000007)) (PreH25 : (0 <= answer)) (PreH26 : (answer < 1000000007)) (PreH27 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH28 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((Znth i p 0) - previous ) <= INT_MAX) ”
.

Definition count_assignments_safety_wit_10_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (2 <= v)) (PreH7 : (v <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= m)) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (increasing p )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH16 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH17 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH18 : (1 <= previous)) (PreH19 : (previous <= n)) (PreH20 : (1 <= value)) (PreH21 : (value <= v)) (PreH22 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH23 : (0 <= square)) (PreH24 : (square < 1000000007)) (PreH25 : (0 <= answer)) (PreH26 : (answer < 1000000007)) (PreH27 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH28 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((INT_MIN) <= ((Znth i p 0) - previous )) ”
.

Definition count_assignments_safety_wit_11 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (2 <= v)) (PreH7 : (v <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= m)) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (increasing p )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH16 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH17 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH18 : (1 <= previous)) (PreH19 : (previous <= n)) (PreH20 : (1 <= value)) (PreH21 : (value <= v)) (PreH22 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH23 : (0 <= square)) (PreH24 : (square < 1000000007)) (PreH25 : (0 <= answer)) (PreH26 : (answer < 1000000007)) (PreH27 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH28 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_assignments_safety_wit_12 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) <> value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full values m d )
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_assignments_safety_wit_13 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((((v - 1 ) * retval_2 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition count_assignments_safety_wit_14 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((v - 1 ) * retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((v - 1 ) * retval_2 )) ”
.

Definition count_assignments_safety_wit_15 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH4 : (((Znth i p 0) - previous ) <> 0)) (PreH5 : (i < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= m)) (PreH14 : (ParallelConstraintArrays m old_p old_d )) (PreH15 : (ParallelConstraintArrays m p d )) (PreH16 : (ParallelConstraintArrays m wp wd )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH18 : (increasing p )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH20 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH21 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH22 : (1 <= previous)) (PreH23 : (previous <= n)) (PreH24 : (1 <= value)) (PreH25 : (value <= v)) (PreH26 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH27 : (0 <= square)) (PreH28 : (square < 1000000007)) (PreH29 : (0 <= answer)) (PreH30 : (answer < 1000000007)) (PreH31 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH32 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((v - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (v - 1 )) ”
.

Definition count_assignments_safety_wit_16 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH4 : (((Znth i p 0) - previous ) <> 0)) (PreH5 : (i < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= m)) (PreH14 : (ParallelConstraintArrays m old_p old_d )) (PreH15 : (ParallelConstraintArrays m p d )) (PreH16 : (ParallelConstraintArrays m wp wd )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH18 : (increasing p )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH20 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH21 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH22 : (1 <= previous)) (PreH23 : (previous <= n)) (PreH24 : (1 <= value)) (PreH25 : (value <= v)) (PreH26 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH27 : (0 <= square)) (PreH28 : (square < 1000000007)) (PreH29 : (0 <= answer)) (PreH30 : (answer < 1000000007)) (PreH31 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH32 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition count_assignments_safety_wit_17 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH4 : (((Znth i p 0) - previous ) <> 0)) (PreH5 : (i < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= m)) (PreH14 : (ParallelConstraintArrays m old_p old_d )) (PreH15 : (ParallelConstraintArrays m p d )) (PreH16 : (ParallelConstraintArrays m wp wd )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH18 : (increasing p )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH20 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH21 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH22 : (1 <= previous)) (PreH23 : (previous <= n)) (PreH24 : (1 <= value)) (PreH25 : (value <= v)) (PreH26 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH27 : (0 <= square)) (PreH28 : (square < 1000000007)) (PreH29 : (0 <= answer)) (PreH30 : (answer < 1000000007)) (PreH31 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH32 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((((Znth i p 0) - previous ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i p 0) - previous ) - 1 )) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH4 : (((Znth i p 0) - previous ) <> 0)) (PreH5 : (i < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= m)) (PreH14 : (ParallelConstraintArrays m old_p old_d )) (PreH15 : (ParallelConstraintArrays m p d )) (PreH16 : (ParallelConstraintArrays m wp wd )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH18 : (increasing p )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH20 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH21 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH22 : (1 <= previous)) (PreH23 : (previous <= n)) (PreH24 : (1 <= value)) (PreH25 : (value <= v)) (PreH26 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH27 : (0 <= square)) (PreH28 : (square < 1000000007)) (PreH29 : (0 <= answer)) (PreH30 : (answer < 1000000007)) (PreH31 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH32 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((((Znth i p 0) - previous ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i p 0) - previous ) - 1 )) ”
).

Definition count_assignments_safety_wit_17_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH4 : (((Znth i p 0) - previous ) <> 0)) (PreH5 : (i < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= m)) (PreH14 : (ParallelConstraintArrays m old_p old_d )) (PreH15 : (ParallelConstraintArrays m p d )) (PreH16 : (ParallelConstraintArrays m wp wd )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH18 : (increasing p )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH20 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH21 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH22 : (1 <= previous)) (PreH23 : (previous <= n)) (PreH24 : (1 <= value)) (PreH25 : (value <= v)) (PreH26 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH27 : (0 <= square)) (PreH28 : (square < 1000000007)) (PreH29 : (0 <= answer)) (PreH30 : (answer < 1000000007)) (PreH31 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH32 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((((Znth i p 0) - previous ) - 1 ) <= INT_MAX) ”
.

Definition count_assignments_safety_wit_17_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH4 : (((Znth i p 0) - previous ) <> 0)) (PreH5 : (i < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= m)) (PreH14 : (ParallelConstraintArrays m old_p old_d )) (PreH15 : (ParallelConstraintArrays m p d )) (PreH16 : (ParallelConstraintArrays m wp wd )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH18 : (increasing p )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH20 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH21 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH22 : (1 <= previous)) (PreH23 : (previous <= n)) (PreH24 : (1 <= value)) (PreH25 : (value <= v)) (PreH26 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH27 : (0 <= square)) (PreH28 : (square < 1000000007)) (PreH29 : (0 <= answer)) (PreH30 : (answer < 1000000007)) (PreH31 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH32 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((INT_MIN) <= (((Znth i p 0) - previous ) - 1 )) ”
.

Definition count_assignments_safety_wit_18 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH4 : (((Znth i p 0) - previous ) <> 0)) (PreH5 : (i < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= m)) (PreH14 : (ParallelConstraintArrays m old_p old_d )) (PreH15 : (ParallelConstraintArrays m p d )) (PreH16 : (ParallelConstraintArrays m wp wd )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH18 : (increasing p )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH20 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH21 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH22 : (1 <= previous)) (PreH23 : (previous <= n)) (PreH24 : (1 <= value)) (PreH25 : (value <= v)) (PreH26 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH27 : (0 <= square)) (PreH28 : (square < 1000000007)) (PreH29 : (0 <= answer)) (PreH30 : (answer < 1000000007)) (PreH31 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH32 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_assignments_safety_wit_19 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition count_assignments_safety_wit_20 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition count_assignments_safety_wit_21 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) )) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) )) ”
).

Definition count_assignments_safety_wit_21_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
.

Definition count_assignments_safety_wit_21_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((INT64_MIN) <= (answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) )) ”
.

Definition count_assignments_safety_wit_22 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition count_assignments_safety_wit_23 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 )) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 )) ”
).

Definition count_assignments_safety_wit_23_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) <= INT64_MAX) ”
.

Definition count_assignments_safety_wit_23_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((INT64_MIN) <= ((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 )) ”
.

Definition count_assignments_safety_wit_24 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) )) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) )) ”
).

Definition count_assignments_safety_wit_24_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
.

Definition count_assignments_safety_wit_24_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((INT64_MIN) <= (retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) )) ”
.

Definition count_assignments_safety_wit_25 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition count_assignments_safety_wit_26 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition count_assignments_safety_wit_27 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |-> (((v - 1 ) * retval_2 ) % ( 1000000007 ) ))
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition count_assignments_safety_wit_28 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) = value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full values m d )
  **  (IntArray.full positions m p )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_assignments_safety_wit_29 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) = value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full values m d )
  **  (IntArray.full positions m p )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_assignments_safety_wit_30 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full values m d )
  **  (IntArray.full positions m p )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i p 0))
  **  ((( &( "value" ) )) # Int  |-> (Znth i d 0))
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> ((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_assignments_safety_wit_31 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full values m d )
  **  (IntArray.full positions m p )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> (Znth i p 0))
  **  ((( &( "value" ) )) # Int  |-> (Znth i d 0))
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> ((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_assignments_safety_wit_32 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square (n - previous ) 1000000007 retval )) (PreH4 : (i >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : (2 <= v)) (PreH10 : (v <= 1000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= m)) (PreH13 : (ParallelConstraintArrays m old_p old_d )) (PreH14 : (ParallelConstraintArrays m p d )) (PreH15 : (ParallelConstraintArrays m wp wd )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH17 : (increasing p )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH19 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH20 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH21 : (1 <= previous)) (PreH22 : (previous <= n)) (PreH23 : (1 <= value)) (PreH24 : (value <= v)) (PreH25 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH26 : (0 <= square)) (PreH27 : (square < 1000000007)) (PreH28 : (0 <= answer)) (PreH29 : (answer < 1000000007)) (PreH30 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH31 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((answer * retval ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition count_assignments_safety_wit_33 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square (n - previous ) 1000000007 retval )) (PreH4 : (i >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : (2 <= v)) (PreH10 : (v <= 1000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= m)) (PreH13 : (ParallelConstraintArrays m old_p old_d )) (PreH14 : (ParallelConstraintArrays m p d )) (PreH15 : (ParallelConstraintArrays m wp wd )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH17 : (increasing p )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH19 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH20 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH21 : (1 <= previous)) (PreH22 : (previous <= n)) (PreH23 : (1 <= value)) (PreH24 : (value <= v)) (PreH25 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH26 : (0 <= square)) (PreH27 : (square < 1000000007)) (PreH28 : (0 <= answer)) (PreH29 : (answer < 1000000007)) (PreH30 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH31 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((answer * retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer * retval )) ”
.

Definition count_assignments_safety_wit_34 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (2 <= v)) (PreH7 : (v <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= m)) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (increasing p )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH16 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH17 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH18 : (1 <= previous)) (PreH19 : (previous <= n)) (PreH20 : (1 <= value)) (PreH21 : (value <= v)) (PreH22 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH23 : (0 <= square)) (PreH24 : (square < 1000000007)) (PreH25 : (0 <= answer)) (PreH26 : (answer < 1000000007)) (PreH27 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH28 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((n - previous ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - previous )) ”
.

Definition count_assignments_safety_wit_35 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square (n - previous ) 1000000007 retval )) (PreH4 : (i >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : (2 <= v)) (PreH10 : (v <= 1000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= m)) (PreH13 : (ParallelConstraintArrays m old_p old_d )) (PreH14 : (ParallelConstraintArrays m p d )) (PreH15 : (ParallelConstraintArrays m wp wd )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH17 : (increasing p )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH19 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH20 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH21 : (1 <= previous)) (PreH22 : (previous <= n)) (PreH23 : (1 <= value)) (PreH24 : (value <= v)) (PreH25 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH26 : (0 <= square)) (PreH27 : (square < 1000000007)) (PreH28 : (0 <= answer)) (PreH29 : (answer < 1000000007)) (PreH30 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH31 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition count_assignments_entail_wit_1 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full values m d )
  **  (IntArray.full positions m p )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (increasing p_2 ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p_2) (0))) /\ (((@Znth Z) (t) (p_2) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d_2) (0)))) /\ (((@Znth Z) (t) (d_2) (0)) <= v))) ”
  &&  “ ((Znth 0 p 0) = ((@Znth Z) ((1 - 1 )) (p_2) (0))) ”
  &&  “ ((Znth 0 d 0) = ((@Znth Z) ((1 - 1 )) (d_2) (0))) ”
  &&  “ (1 <= (Znth 0 p 0)) ”
  &&  “ ((Znth 0 p 0) <= n) ”
  &&  “ (1 <= (Znth 0 d 0)) ”
  &&  “ ((Znth 0 d 0) <= v) ”
  &&  “ (((v * v ) % ( 1000000007 ) ) = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (((v * v ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) (1) (p_2)) ((@sublist Z) (0) (1) (d_2)) ) ”
  &&  “ (retval = ((LostAssignmentCount ((Znth 0 p 0)) (v) (((@sublist Z) (0) (1) (p_2))) (((@sublist Z) (0) (1) (d_2)))) % ( 1000000007 ) )) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  TT && emp 
|--
  “ (retval = ((LostAssignmentCount ((Znth 0 p 0)) (v) (((@sublist Z) (0) (1) (p))) (((@sublist Z) (0) (1) (d)))) % ( 1000000007 ) )) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) (1) (p)) ((@sublist Z) (0) (1) (d)) ) ”
  &&  “ (((v * v ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((v * v ) % ( 1000000007 ) )) ”
  &&  “ ((Znth 0 d 0) <= v) ”
  &&  “ (1 <= (Znth 0 d 0)) ”
  &&  “ ((Znth 0 p 0) <= n) ”
  &&  “ (1 <= (Znth 0 p 0)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v))) ”
  &&  emp
).

Definition count_assignments_entail_wit_1_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (retval = ((LostAssignmentCount ((Znth 0 p 0)) (v) (((@sublist Z) (0) (1) (p))) (((@sublist Z) (0) (1) (d)))) % ( 1000000007 ) ))
.

Definition count_assignments_entail_wit_1_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (UnaryConsistent ((@sublist Z) (0) (1) (p)) ((@sublist Z) (0) (1) (d)) )
.

Definition count_assignments_entail_wit_1_split_goal_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (((v * v ) % ( 1000000007 ) ) < 1000000007)
.

Definition count_assignments_entail_wit_1_split_goal_4 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (0 <= ((v * v ) % ( 1000000007 ) ))
.

Definition count_assignments_entail_wit_1_split_goal_5 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  ((Znth 0 d 0) <= v)
.

Definition count_assignments_entail_wit_1_split_goal_6 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (1 <= (Znth 0 d 0))
.

Definition count_assignments_entail_wit_1_split_goal_7 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  ((Znth 0 p 0) <= n)
.

Definition count_assignments_entail_wit_1_split_goal_8 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (1 <= (Znth 0 p 0))
.

Definition count_assignments_entail_wit_1_split_goal_9 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))
.

Definition count_assignments_entail_wit_2_1 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) = value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full values m d )
  **  (IntArray.full positions m p )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (increasing p_2 ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p_2) (0))) /\ (((@Znth Z) (t) (p_2) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d_2) (0)))) /\ (((@Znth Z) (t) (d_2) (0)) <= v))) ”
  &&  “ (previous = ((@Znth Z) (((i + 1 ) - 1 )) (p_2) (0))) ”
  &&  “ (value = ((@Znth Z) (((i + 1 ) - 1 )) (d_2) (0))) ”
  &&  “ (1 <= previous) ”
  &&  “ (previous <= n) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= v) ”
  &&  “ (square = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) ((i + 1 )) (p_2)) ((@sublist Z) (0) ((i + 1 )) (d_2)) ) ”
  &&  “ (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) ((i + 1 )) (p_2))) (((@sublist Z) (0) ((i + 1 )) (d_2)))) % ( 1000000007 ) )) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) = value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  TT && emp 
|--
  “ (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) ((i + 1 )) (p))) (((@sublist Z) (0) ((i + 1 )) (d)))) % ( 1000000007 ) )) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) ((i + 1 )) (p)) ((@sublist Z) (0) ((i + 1 )) (d)) ) ”
  &&  “ (value = ((@Znth Z) (((i + 1 ) - 1 )) (d) (0))) ”
  &&  “ (previous = ((@Znth Z) (((i + 1 ) - 1 )) (p) (0))) ”
  &&  emp
).

Definition count_assignments_entail_wit_2_1_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) = value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) ((i + 1 )) (p))) (((@sublist Z) (0) ((i + 1 )) (d)))) % ( 1000000007 ) ))
.

Definition count_assignments_entail_wit_2_1_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) = value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (UnaryConsistent ((@sublist Z) (0) ((i + 1 )) (p)) ((@sublist Z) (0) ((i + 1 )) (d)) )
.

Definition count_assignments_entail_wit_2_1_split_goal_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) = value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (value = ((@Znth Z) (((i + 1 ) - 1 )) (d) (0)))
.

Definition count_assignments_entail_wit_2_1_split_goal_4 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) = value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (previous = ((@Znth Z) (((i + 1 ) - 1 )) (p) (0)))
.

Definition count_assignments_entail_wit_2_2 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full values m d )
  **  (IntArray.full positions m p )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p_2 d_2 ) ”
  &&  “ (ParallelConstraintArrays m wp_2 wd_2 ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (increasing p_2 ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p_2) (0))) /\ (((@Znth Z) (t) (p_2) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d_2) (0)))) /\ (((@Znth Z) (t) (d_2) (0)) <= v))) ”
  &&  “ ((Znth i p 0) = ((@Znth Z) (((i + 1 ) - 1 )) (p_2) (0))) ”
  &&  “ ((Znth i d 0) = ((@Znth Z) (((i + 1 ) - 1 )) (d_2) (0))) ”
  &&  “ (1 <= (Znth i p 0)) ”
  &&  “ ((Znth i p 0) <= n) ”
  &&  “ (1 <= (Znth i d 0)) ”
  &&  “ ((Znth i d 0) <= v) ”
  &&  “ (square = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= ((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) ”
  &&  “ (((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) ((i + 1 )) (p_2)) ((@sublist Z) (0) ((i + 1 )) (d_2)) ) ”
  &&  “ (((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) = ((LostAssignmentCount ((Znth i p 0)) (v) (((@sublist Z) (0) ((i + 1 )) (p_2))) (((@sublist Z) (0) ((i + 1 )) (d_2)))) % ( 1000000007 ) )) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  TT && emp 
|--
  “ (((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) = ((LostAssignmentCount ((Znth i p 0)) (v) (((@sublist Z) (0) ((i + 1 )) (p))) (((@sublist Z) (0) ((i + 1 )) (d)))) % ( 1000000007 ) )) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) ((i + 1 )) (p)) ((@sublist Z) (0) ((i + 1 )) (d)) ) ”
  &&  “ (((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) )) ”
  &&  “ ((Znth i d 0) <= v) ”
  &&  “ (1 <= (Znth i d 0)) ”
  &&  “ ((Znth i p 0) <= n) ”
  &&  “ (1 <= (Znth i p 0)) ”
  &&  “ ((Znth i d 0) = ((@Znth Z) (((i + 1 ) - 1 )) (d) (0))) ”
  &&  “ ((Znth i p 0) = ((@Znth Z) (((i + 1 ) - 1 )) (p) (0))) ”
  &&  emp
).

Definition count_assignments_entail_wit_2_2_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) = ((LostAssignmentCount ((Znth i p 0)) (v) (((@sublist Z) (0) ((i + 1 )) (p))) (((@sublist Z) (0) ((i + 1 )) (d)))) % ( 1000000007 ) ))
.

Definition count_assignments_entail_wit_2_2_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (UnaryConsistent ((@sublist Z) (0) ((i + 1 )) (p)) ((@sublist Z) (0) ((i + 1 )) (d)) )
.

Definition count_assignments_entail_wit_2_2_split_goal_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) < 1000000007)
.

Definition count_assignments_entail_wit_2_2_split_goal_4 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (0 <= ((answer * (((retval - (((v - 1 ) * retval_2 ) % ( 1000000007 ) ) ) + 1000000007 ) % ( 1000000007 ) ) ) % ( 1000000007 ) ))
.

Definition count_assignments_entail_wit_2_2_split_goal_5 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((Znth i d 0) <= v)
.

Definition count_assignments_entail_wit_2_2_split_goal_6 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (1 <= (Znth i d 0))
.

Definition count_assignments_entail_wit_2_2_split_goal_7 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((Znth i p 0) <= n)
.

Definition count_assignments_entail_wit_2_2_split_goal_8 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (1 <= (Znth i p 0))
.

Definition count_assignments_entail_wit_2_2_split_goal_9 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((Znth i d 0) = ((@Znth Z) (((i + 1 ) - 1 )) (d) (0)))
.

Definition count_assignments_entail_wit_2_2_split_goal_10 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((Znth i p 0) = ((@Znth Z) (((i + 1 ) - 1 )) (p) (0)))
.

Definition count_assignments_return_wit_1 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square (n - previous ) 1000000007 retval )) (PreH4 : (i >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : (2 <= v)) (PreH10 : (v <= 1000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= m)) (PreH13 : (ParallelConstraintArrays m old_p old_d )) (PreH14 : (ParallelConstraintArrays m p d )) (PreH15 : (ParallelConstraintArrays m wp wd )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH17 : (increasing p )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH19 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH20 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH21 : (1 <= previous)) (PreH22 : (previous <= n)) (PreH23 : (1 <= value)) (PreH24 : (value <= v)) (PreH25 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH26 : (0 <= square)) (PreH27 : (square < 1000000007)) (PreH28 : (0 <= answer)) (PreH29 : (answer < 1000000007)) (PreH30 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH31 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= ((answer * retval ) % ( 1000000007 ) )) ”
  &&  “ (((answer * retval ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (((answer * retval ) % ( 1000000007 ) ) = ((LostAssignmentCount (n) (v) (old_p) (old_d)) % ( 1000000007 ) )) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (increasing p_2 ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square (n - previous ) 1000000007 retval )) (PreH4 : (i >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : (2 <= v)) (PreH10 : (v <= 1000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= m)) (PreH13 : (ParallelConstraintArrays m old_p old_d )) (PreH14 : (ParallelConstraintArrays m p d )) (PreH15 : (ParallelConstraintArrays m wp wd )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH17 : (increasing p )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH19 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH20 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH21 : (1 <= previous)) (PreH22 : (previous <= n)) (PreH23 : (1 <= value)) (PreH24 : (value <= v)) (PreH25 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH26 : (0 <= square)) (PreH27 : (square < 1000000007)) (PreH28 : (0 <= answer)) (PreH29 : (answer < 1000000007)) (PreH30 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH31 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  TT && emp 
|--
  “ (((answer * retval ) % ( 1000000007 ) ) = ((LostAssignmentCount (n) (v) (old_p) (old_d)) % ( 1000000007 ) )) ”
  &&  “ (((answer * retval ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((answer * retval ) % ( 1000000007 ) )) ”
  &&  emp
).

Definition count_assignments_return_wit_1_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square (n - previous ) 1000000007 retval )) (PreH4 : (i >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : (2 <= v)) (PreH10 : (v <= 1000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= m)) (PreH13 : (ParallelConstraintArrays m old_p old_d )) (PreH14 : (ParallelConstraintArrays m p d )) (PreH15 : (ParallelConstraintArrays m wp wd )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH17 : (increasing p )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH19 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH20 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH21 : (1 <= previous)) (PreH22 : (previous <= n)) (PreH23 : (1 <= value)) (PreH24 : (value <= v)) (PreH25 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH26 : (0 <= square)) (PreH27 : (square < 1000000007)) (PreH28 : (0 <= answer)) (PreH29 : (answer < 1000000007)) (PreH30 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH31 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (((answer * retval ) % ( 1000000007 ) ) = ((LostAssignmentCount (n) (v) (old_p) (old_d)) % ( 1000000007 ) ))
.

Definition count_assignments_return_wit_1_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square (n - previous ) 1000000007 retval )) (PreH4 : (i >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : (2 <= v)) (PreH10 : (v <= 1000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= m)) (PreH13 : (ParallelConstraintArrays m old_p old_d )) (PreH14 : (ParallelConstraintArrays m p d )) (PreH15 : (ParallelConstraintArrays m wp wd )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH17 : (increasing p )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH19 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH20 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH21 : (1 <= previous)) (PreH22 : (previous <= n)) (PreH23 : (1 <= value)) (PreH24 : (value <= v)) (PreH25 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH26 : (0 <= square)) (PreH27 : (square < 1000000007)) (PreH28 : (0 <= answer)) (PreH29 : (answer < 1000000007)) (PreH30 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH31 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (((answer * retval ) % ( 1000000007 ) ) < 1000000007)
.

Definition count_assignments_return_wit_1_split_goal_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square (n - previous ) 1000000007 retval )) (PreH4 : (i >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000000000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : (2 <= v)) (PreH10 : (v <= 1000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= m)) (PreH13 : (ParallelConstraintArrays m old_p old_d )) (PreH14 : (ParallelConstraintArrays m p d )) (PreH15 : (ParallelConstraintArrays m wp wd )) (PreH16 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH17 : (increasing p )) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH19 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH20 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH21 : (1 <= previous)) (PreH22 : (previous <= n)) (PreH23 : (1 <= value)) (PreH24 : (value <= v)) (PreH25 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH26 : (0 <= square)) (PreH27 : (square < 1000000007)) (PreH28 : (0 <= answer)) (PreH29 : (answer < 1000000007)) (PreH30 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH31 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (0 <= ((answer * retval ) % ( 1000000007 ) ))
.

Definition count_assignments_return_wit_2 :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) <> value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full values m d )
  **  (IntArray.full positions m p )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  EX (p_2: (@list Z))  (d_2: (@list Z))  (wp_2: (@list Z))  (wd_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 < 1000000007) ”
  &&  “ (0 = ((LostAssignmentCount (n) (v) (old_p) (old_d)) % ( 1000000007 ) )) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p_2) (d_2)) ) ”
  &&  “ (increasing p_2 ) ”
  &&  (IntArray.full positions m p_2 )
  **  (IntArray.full values m d_2 )
  **  (IntArray.full work_positions m wp_2 )
  **  (IntArray.full work_values m wd_2 )
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) <> value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  TT && emp 
|--
  “ (0 = ((LostAssignmentCount (n) (v) (old_p) (old_d)) % ( 1000000007 ) )) ”
  &&  emp
).

Definition count_assignments_return_wit_2_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : ((Znth i d 0) <> value)) (PreH2 : (((Znth i p 0) - previous ) = 0)) (PreH3 : (i < m)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000000000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100000)) (PreH8 : (2 <= v)) (PreH9 : (v <= 1000000000)) (PreH10 : (1 <= i)) (PreH11 : (i <= m)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m p d )) (PreH14 : (ParallelConstraintArrays m wp wd )) (PreH15 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH16 : (increasing p )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH18 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH19 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH20 : (1 <= previous)) (PreH21 : (previous <= n)) (PreH22 : (1 <= value)) (PreH23 : (value <= v)) (PreH24 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH25 : (0 <= square)) (PreH26 : (square < 1000000007)) (PreH27 : (0 <= answer)) (PreH28 : (answer < 1000000007)) (PreH29 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH30 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (0 = ((LostAssignmentCount (n) (v) (old_p) (old_d)) % ( 1000000007 ) ))
.

Definition count_assignments_partial_solve_wit_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000000000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : (2 <= v)) (PreH6 : (v <= 1000000000)) (PreH7 : (ParallelConstraintArrays m old_p old_d )) (PreH8 : (ParallelConstraintArrays m old_wp old_wd )) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m old_p )
  **  (IntArray.full values m old_d )
  **  (IntArray.full work_positions m old_wp )
  **  (IntArray.full work_values m old_wd )
|--
  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m old_wp old_wd ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m old_wp old_wd ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v))) ”
  &&  (IntArray.full positions m old_p )
  **  (IntArray.full values m old_d )
  **  (IntArray.full work_positions m old_wp )
  **  (IntArray.full work_values m old_wd )
.

Definition count_assignments_partial_solve_wit_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m old_wp old_wd ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v))) ”
  &&  (((positions + (0 * sizeof(INT)))) # Int  |-> (Znth 0 p 0))
  **  (IntArray.missing_i positions 0 0 m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_3_pure :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (((Znth 0 p 0) - 1 ) <= 1000000000) ”
  &&  “ (0 <= ((Znth 0 p 0) - 1 )) ”
  &&  “ (((v * v ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((v * v ) % ( 1000000007 ) )) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (((v * v ) % ( 1000000007 ) ) <= INT64_MAX)) (PreH2 : (((v * v ) % ( 1000000007 ) ) >= INT64_MIN)) (PreH3 : (v <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (v >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (increasing p )) (PreH14 : (1 <= n)) (PreH15 : (n <= 1000000000)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m old_wp old_wd )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (0 <= ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (((v * v ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((Znth 0 p 0) - 1 )) ”
  &&  “ (((Znth 0 p 0) - 1 ) <= 1000000000) ”
).

Definition count_assignments_partial_solve_wit_3_pure_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (((v * v ) % ( 1000000007 ) ) <= INT64_MAX)) (PreH2 : (((v * v ) % ( 1000000007 ) ) >= INT64_MIN)) (PreH3 : (v <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (v >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (increasing p )) (PreH14 : (1 <= n)) (PreH15 : (n <= 1000000000)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m old_wp old_wd )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (0 <= ((v * v ) % ( 1000000007 ) )) ”
.

Definition count_assignments_partial_solve_wit_3_pure_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (((v * v ) % ( 1000000007 ) ) <= INT64_MAX)) (PreH2 : (((v * v ) % ( 1000000007 ) ) >= INT64_MIN)) (PreH3 : (v <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (v >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (increasing p )) (PreH14 : (1 <= n)) (PreH15 : (n <= 1000000000)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m old_wp old_wd )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (((v * v ) % ( 1000000007 ) ) < 1000000007) ”
.

Definition count_assignments_partial_solve_wit_3_pure_split_goal_3 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (((v * v ) % ( 1000000007 ) ) <= INT64_MAX)) (PreH2 : (((v * v ) % ( 1000000007 ) ) >= INT64_MIN)) (PreH3 : (v <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (v >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (increasing p )) (PreH14 : (1 <= n)) (PreH15 : (n <= 1000000000)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m old_wp old_wd )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (0 <= ((Znth 0 p 0) - 1 )) ”
.

Definition count_assignments_partial_solve_wit_3_pure_split_goal_4 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (((v * v ) % ( 1000000007 ) ) <= INT64_MAX)) (PreH2 : (((v * v ) % ( 1000000007 ) ) >= INT64_MIN)) (PreH3 : (v <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (v >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (ParallelConstraintArrays m old_p old_d )) (PreH10 : (ParallelConstraintArrays m p d )) (PreH11 : (ParallelConstraintArrays m wp wd )) (PreH12 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH13 : (increasing p )) (PreH14 : (1 <= n)) (PreH15 : (n <= 1000000000)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100000)) (PreH18 : (2 <= v)) (PreH19 : (v <= 1000000000)) (PreH20 : (ParallelConstraintArrays m old_p old_d )) (PreH21 : (ParallelConstraintArrays m old_wp old_wd )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "square" ) )) # Int64  |-> ((v * v ) % ( 1000000007 ) ))
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
|--
  “ (((Znth 0 p 0) - 1 ) <= 1000000000) ”
.

Definition count_assignments_partial_solve_wit_3_aux :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z))  (PreH1 : (ParallelConstraintArrays m old_p old_d )) (PreH2 : (ParallelConstraintArrays m p d )) (PreH3 : (ParallelConstraintArrays m wp wd )) (PreH4 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH5 : (increasing p )) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (ParallelConstraintArrays m old_p old_d )) (PreH13 : (ParallelConstraintArrays m old_wp old_wd )) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (((v * v ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((Znth 0 p 0) - 1 )) ”
  &&  “ (((Znth 0 p 0) - 1 ) <= 1000000000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m old_wp old_wd ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v))) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_3 := count_assignments_partial_solve_wit_3_pure -> count_assignments_partial_solve_wit_3_aux.

Definition count_assignments_partial_solve_wit_4 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval ) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m old_wp old_wd ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v))) ”
  &&  (((positions + (0 * sizeof(INT)))) # Int  |-> (Znth 0 p 0))
  **  (IntArray.missing_i positions 0 0 m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_5 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (old_wp: (@list Z)) (old_wd: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval )) (PreH4 : (ParallelConstraintArrays m old_p old_d )) (PreH5 : (ParallelConstraintArrays m p d )) (PreH6 : (ParallelConstraintArrays m wp wd )) (PreH7 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH8 : (increasing p )) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (ParallelConstraintArrays m old_p old_d )) (PreH16 : (ParallelConstraintArrays m old_wp old_wd )) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v)))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModularPower ((v * v ) % ( 1000000007 ) ) ((Znth 0 p 0) - 1 ) 1000000007 retval ) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m old_wp old_wd ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (old_p) (0))) /\ (((@Znth Z) (t) (old_p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (old_d) (0)))) /\ (((@Znth Z) (t) (old_d) (0)) <= v))) ”
  &&  (((values + (0 * sizeof(INT)))) # Int  |-> (Znth 0 d 0))
  **  (IntArray.missing_i values 0 0 m d )
  **  (IntArray.full positions m p )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_6 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (2 <= v)) (PreH7 : (v <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= m)) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (increasing p )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH16 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH17 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH18 : (1 <= previous)) (PreH19 : (previous <= n)) (PreH20 : (1 <= value)) (PreH21 : (value <= v)) (PreH22 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH23 : (0 <= square)) (PreH24 : (square < 1000000007)) (PreH25 : (0 <= answer)) (PreH26 : (answer < 1000000007)) (PreH27 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH28 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v))) ”
  &&  “ (previous = ((@Znth Z) ((i - 1 )) (p) (0))) ”
  &&  “ (value = ((@Znth Z) ((i - 1 )) (d) (0))) ”
  &&  “ (1 <= previous) ”
  &&  “ (previous <= n) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= v) ”
  &&  “ (square = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) ) ”
  &&  “ (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) )) ”
  &&  (((positions + (i * sizeof(INT)))) # Int  |-> (Znth i p 0))
  **  (IntArray.missing_i positions i 0 m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_7 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (((Znth i p 0) - previous ) = 0)) (PreH2 : (i < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (2 <= v)) (PreH8 : (v <= 1000000000)) (PreH9 : (1 <= i)) (PreH10 : (i <= m)) (PreH11 : (ParallelConstraintArrays m old_p old_d )) (PreH12 : (ParallelConstraintArrays m p d )) (PreH13 : (ParallelConstraintArrays m wp wd )) (PreH14 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH15 : (increasing p )) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH17 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH18 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH19 : (1 <= previous)) (PreH20 : (previous <= n)) (PreH21 : (1 <= value)) (PreH22 : (value <= v)) (PreH23 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH24 : (0 <= square)) (PreH25 : (square < 1000000007)) (PreH26 : (0 <= answer)) (PreH27 : (answer < 1000000007)) (PreH28 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH29 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((Znth i p 0) - previous ) = 0) ”
  &&  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v))) ”
  &&  “ (previous = ((@Znth Z) ((i - 1 )) (p) (0))) ”
  &&  “ (value = ((@Znth Z) ((i - 1 )) (d) (0))) ”
  &&  “ (1 <= previous) ”
  &&  “ (previous <= n) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= v) ”
  &&  “ (square = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) ) ”
  &&  “ (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) )) ”
  &&  (((values + (i * sizeof(INT)))) # Int  |-> (Znth i d 0))
  **  (IntArray.missing_i values i 0 m d )
  **  (IntArray.full positions m p )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_8_pure :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (((Znth i p 0) - previous ) <> 0)) (PreH2 : (i < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (2 <= v)) (PreH8 : (v <= 1000000000)) (PreH9 : (1 <= i)) (PreH10 : (i <= m)) (PreH11 : (ParallelConstraintArrays m old_p old_d )) (PreH12 : (ParallelConstraintArrays m p d )) (PreH13 : (ParallelConstraintArrays m wp wd )) (PreH14 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH15 : (increasing p )) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH17 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH18 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH19 : (1 <= previous)) (PreH20 : (previous <= n)) (PreH21 : (1 <= value)) (PreH22 : (value <= v)) (PreH23 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH24 : (0 <= square)) (PreH25 : (square < 1000000007)) (PreH26 : (0 <= answer)) (PreH27 : (answer < 1000000007)) (PreH28 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH29 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "ways" ) )) # Int64  |->_)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((Znth i p 0) - previous ) <= 1000000000) ”
  &&  “ (0 <= ((Znth i p 0) - previous )) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (answer <= INT64_MAX)) (PreH2 : (square <= INT64_MAX)) (PreH3 : (answer >= INT64_MIN)) (PreH4 : (square >= INT64_MIN)) (PreH5 : (value <= INT_MAX)) (PreH6 : (previous <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (((Znth i p 0) - previous ) <= INT_MAX)) (PreH12 : (value >= INT_MIN)) (PreH13 : (previous >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (v >= INT_MIN)) (PreH16 : (m >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (((Znth i p 0) - previous ) >= INT_MIN)) (PreH19 : (((Znth i p 0) - previous ) <> 0)) (PreH20 : (i < m)) (PreH21 : (1 <= n)) (PreH22 : (n <= 1000000000)) (PreH23 : (1 <= m)) (PreH24 : (m <= 100000)) (PreH25 : (2 <= v)) (PreH26 : (v <= 1000000000)) (PreH27 : (1 <= i)) (PreH28 : (i <= m)) (PreH29 : (ParallelConstraintArrays m old_p old_d )) (PreH30 : (ParallelConstraintArrays m p d )) (PreH31 : (ParallelConstraintArrays m wp wd )) (PreH32 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH33 : (increasing p )) (PreH34 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH35 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH36 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH37 : (1 <= previous)) (PreH38 : (previous <= n)) (PreH39 : (1 <= value)) (PreH40 : (value <= v)) (PreH41 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH42 : (0 <= square)) (PreH43 : (square < 1000000007)) (PreH44 : (0 <= answer)) (PreH45 : (answer < 1000000007)) (PreH46 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH47 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "ways" ) )) # Int64  |->_)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= ((Znth i p 0) - previous )) ”
  &&  “ (((Znth i p 0) - previous ) <= 1000000000) ”
).

Definition count_assignments_partial_solve_wit_8_pure_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (answer <= INT64_MAX)) (PreH2 : (square <= INT64_MAX)) (PreH3 : (answer >= INT64_MIN)) (PreH4 : (square >= INT64_MIN)) (PreH5 : (value <= INT_MAX)) (PreH6 : (previous <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (((Znth i p 0) - previous ) <= INT_MAX)) (PreH12 : (value >= INT_MIN)) (PreH13 : (previous >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (v >= INT_MIN)) (PreH16 : (m >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (((Znth i p 0) - previous ) >= INT_MIN)) (PreH19 : (((Znth i p 0) - previous ) <> 0)) (PreH20 : (i < m)) (PreH21 : (1 <= n)) (PreH22 : (n <= 1000000000)) (PreH23 : (1 <= m)) (PreH24 : (m <= 100000)) (PreH25 : (2 <= v)) (PreH26 : (v <= 1000000000)) (PreH27 : (1 <= i)) (PreH28 : (i <= m)) (PreH29 : (ParallelConstraintArrays m old_p old_d )) (PreH30 : (ParallelConstraintArrays m p d )) (PreH31 : (ParallelConstraintArrays m wp wd )) (PreH32 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH33 : (increasing p )) (PreH34 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH35 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH36 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH37 : (1 <= previous)) (PreH38 : (previous <= n)) (PreH39 : (1 <= value)) (PreH40 : (value <= v)) (PreH41 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH42 : (0 <= square)) (PreH43 : (square < 1000000007)) (PreH44 : (0 <= answer)) (PreH45 : (answer < 1000000007)) (PreH46 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH47 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "ways" ) )) # Int64  |->_)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= ((Znth i p 0) - previous )) ”
.

Definition count_assignments_partial_solve_wit_8_pure_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (answer <= INT64_MAX)) (PreH2 : (square <= INT64_MAX)) (PreH3 : (answer >= INT64_MIN)) (PreH4 : (square >= INT64_MIN)) (PreH5 : (value <= INT_MAX)) (PreH6 : (previous <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (v <= INT_MAX)) (PreH9 : (m <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (((Znth i p 0) - previous ) <= INT_MAX)) (PreH12 : (value >= INT_MIN)) (PreH13 : (previous >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (v >= INT_MIN)) (PreH16 : (m >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (((Znth i p 0) - previous ) >= INT_MIN)) (PreH19 : (((Znth i p 0) - previous ) <> 0)) (PreH20 : (i < m)) (PreH21 : (1 <= n)) (PreH22 : (n <= 1000000000)) (PreH23 : (1 <= m)) (PreH24 : (m <= 100000)) (PreH25 : (2 <= v)) (PreH26 : (v <= 1000000000)) (PreH27 : (1 <= i)) (PreH28 : (i <= m)) (PreH29 : (ParallelConstraintArrays m old_p old_d )) (PreH30 : (ParallelConstraintArrays m p d )) (PreH31 : (ParallelConstraintArrays m wp wd )) (PreH32 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH33 : (increasing p )) (PreH34 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH35 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH36 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH37 : (1 <= previous)) (PreH38 : (previous <= n)) (PreH39 : (1 <= value)) (PreH40 : (value <= v)) (PreH41 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH42 : (0 <= square)) (PreH43 : (square < 1000000007)) (PreH44 : (0 <= answer)) (PreH45 : (answer < 1000000007)) (PreH46 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH47 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "ways" ) )) # Int64  |->_)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (((Znth i p 0) - previous ) <= 1000000000) ”
.

Definition count_assignments_partial_solve_wit_8_aux :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (((Znth i p 0) - previous ) <> 0)) (PreH2 : (i < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000000000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (2 <= v)) (PreH8 : (v <= 1000000000)) (PreH9 : (1 <= i)) (PreH10 : (i <= m)) (PreH11 : (ParallelConstraintArrays m old_p old_d )) (PreH12 : (ParallelConstraintArrays m p d )) (PreH13 : (ParallelConstraintArrays m wp wd )) (PreH14 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH15 : (increasing p )) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH17 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH18 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH19 : (1 <= previous)) (PreH20 : (previous <= n)) (PreH21 : (1 <= value)) (PreH22 : (value <= v)) (PreH23 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH24 : (0 <= square)) (PreH25 : (square < 1000000007)) (PreH26 : (0 <= answer)) (PreH27 : (answer < 1000000007)) (PreH28 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH29 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= ((Znth i p 0) - previous )) ”
  &&  “ (((Znth i p 0) - previous ) <= 1000000000) ”
  &&  “ (((Znth i p 0) - previous ) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v))) ”
  &&  “ (previous = ((@Znth Z) ((i - 1 )) (p) (0))) ”
  &&  “ (value = ((@Znth Z) ((i - 1 )) (d) (0))) ”
  &&  “ (1 <= previous) ”
  &&  “ (previous <= n) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= v) ”
  &&  “ (square = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) ) ”
  &&  “ (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) )) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_8 := count_assignments_partial_solve_wit_8_pure -> count_assignments_partial_solve_wit_8_aux.

Definition count_assignments_partial_solve_wit_9_pure :=
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH4 : (((Znth i p 0) - previous ) <> 0)) (PreH5 : (i < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= m)) (PreH14 : (ParallelConstraintArrays m old_p old_d )) (PreH15 : (ParallelConstraintArrays m p d )) (PreH16 : (ParallelConstraintArrays m wp wd )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH18 : (increasing p )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH20 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH21 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH22 : (1 <= previous)) (PreH23 : (previous <= n)) (PreH24 : (1 <= value)) (PreH25 : (value <= v)) (PreH26 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH27 : (0 <= square)) (PreH28 : (square < 1000000007)) (PreH29 : (0 <= answer)) (PreH30 : (answer < 1000000007)) (PreH31 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH32 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((((Znth i p 0) - previous ) - 1 ) <= 1000000000) ”
  &&  “ (0 <= (((Znth i p 0) - previous ) - 1 )) ”
) \/
(
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (answer <= INT64_MAX)) (PreH2 : (square <= INT64_MAX)) (PreH3 : (retval <= INT64_MAX)) (PreH4 : (answer >= INT64_MIN)) (PreH5 : (square >= INT64_MIN)) (PreH6 : (retval >= INT64_MIN)) (PreH7 : (value <= INT_MAX)) (PreH8 : (previous <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (((Znth i p 0) - previous ) <= INT_MAX)) (PreH14 : (value >= INT_MIN)) (PreH15 : (previous >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (m >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : (((Znth i p 0) - previous ) >= INT_MIN)) (PreH21 : (0 <= retval)) (PreH22 : (retval < 1000000007)) (PreH23 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH24 : (((Znth i p 0) - previous ) <> 0)) (PreH25 : (i < m)) (PreH26 : (1 <= n)) (PreH27 : (n <= 1000000000)) (PreH28 : (1 <= m)) (PreH29 : (m <= 100000)) (PreH30 : (2 <= v)) (PreH31 : (v <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= m)) (PreH34 : (ParallelConstraintArrays m old_p old_d )) (PreH35 : (ParallelConstraintArrays m p d )) (PreH36 : (ParallelConstraintArrays m wp wd )) (PreH37 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH38 : (increasing p )) (PreH39 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH40 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH41 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH42 : (1 <= previous)) (PreH43 : (previous <= n)) (PreH44 : (1 <= value)) (PreH45 : (value <= v)) (PreH46 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH47 : (0 <= square)) (PreH48 : (square < 1000000007)) (PreH49 : (0 <= answer)) (PreH50 : (answer < 1000000007)) (PreH51 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH52 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= (((Znth i p 0) - previous ) - 1 )) ”
  &&  “ ((((Znth i p 0) - previous ) - 1 ) <= 1000000000) ”
).

Definition count_assignments_partial_solve_wit_9_pure_split_goal_1 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (answer <= INT64_MAX)) (PreH2 : (square <= INT64_MAX)) (PreH3 : (retval <= INT64_MAX)) (PreH4 : (answer >= INT64_MIN)) (PreH5 : (square >= INT64_MIN)) (PreH6 : (retval >= INT64_MIN)) (PreH7 : (value <= INT_MAX)) (PreH8 : (previous <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (((Znth i p 0) - previous ) <= INT_MAX)) (PreH14 : (value >= INT_MIN)) (PreH15 : (previous >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (m >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : (((Znth i p 0) - previous ) >= INT_MIN)) (PreH21 : (0 <= retval)) (PreH22 : (retval < 1000000007)) (PreH23 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH24 : (((Znth i p 0) - previous ) <> 0)) (PreH25 : (i < m)) (PreH26 : (1 <= n)) (PreH27 : (n <= 1000000000)) (PreH28 : (1 <= m)) (PreH29 : (m <= 100000)) (PreH30 : (2 <= v)) (PreH31 : (v <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= m)) (PreH34 : (ParallelConstraintArrays m old_p old_d )) (PreH35 : (ParallelConstraintArrays m p d )) (PreH36 : (ParallelConstraintArrays m wp wd )) (PreH37 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH38 : (increasing p )) (PreH39 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH40 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH41 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH42 : (1 <= previous)) (PreH43 : (previous <= n)) (PreH44 : (1 <= value)) (PreH45 : (value <= v)) (PreH46 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH47 : (0 <= square)) (PreH48 : (square < 1000000007)) (PreH49 : (0 <= answer)) (PreH50 : (answer < 1000000007)) (PreH51 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH52 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= (((Znth i p 0) - previous ) - 1 )) ”
.

Definition count_assignments_partial_solve_wit_9_pure_split_goal_2 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (answer <= INT64_MAX)) (PreH2 : (square <= INT64_MAX)) (PreH3 : (retval <= INT64_MAX)) (PreH4 : (answer >= INT64_MIN)) (PreH5 : (square >= INT64_MIN)) (PreH6 : (retval >= INT64_MIN)) (PreH7 : (value <= INT_MAX)) (PreH8 : (previous <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (v <= INT_MAX)) (PreH11 : (m <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (((Znth i p 0) - previous ) <= INT_MAX)) (PreH14 : (value >= INT_MIN)) (PreH15 : (previous >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (v >= INT_MIN)) (PreH18 : (m >= INT_MIN)) (PreH19 : (n >= INT_MIN)) (PreH20 : (((Znth i p 0) - previous ) >= INT_MIN)) (PreH21 : (0 <= retval)) (PreH22 : (retval < 1000000007)) (PreH23 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH24 : (((Znth i p 0) - previous ) <> 0)) (PreH25 : (i < m)) (PreH26 : (1 <= n)) (PreH27 : (n <= 1000000000)) (PreH28 : (1 <= m)) (PreH29 : (m <= 100000)) (PreH30 : (2 <= v)) (PreH31 : (v <= 1000000000)) (PreH32 : (1 <= i)) (PreH33 : (i <= m)) (PreH34 : (ParallelConstraintArrays m old_p old_d )) (PreH35 : (ParallelConstraintArrays m p d )) (PreH36 : (ParallelConstraintArrays m wp wd )) (PreH37 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH38 : (increasing p )) (PreH39 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH40 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH41 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH42 : (1 <= previous)) (PreH43 : (previous <= n)) (PreH44 : (1 <= value)) (PreH45 : (value <= v)) (PreH46 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH47 : (0 <= square)) (PreH48 : (square < 1000000007)) (PreH49 : (0 <= answer)) (PreH50 : (answer < 1000000007)) (PreH51 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH52 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  ((( &( "bad" ) )) # Int64  |->_)
  **  ((( &( "ways" ) )) # Int64  |-> retval)
  **  (IntArray.full positions m p )
  **  ((( &( "distance" ) )) # Int  |-> ((Znth i p 0) - previous ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "positions" ) )) # Ptr  |-> positions)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "work_positions" ) )) # Ptr  |-> work_positions)
  **  ((( &( "work_values" ) )) # Ptr  |-> work_values)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "square" ) )) # Int64  |-> square)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ ((((Znth i p 0) - previous ) - 1 ) <= 1000000000) ”
.

Definition count_assignments_partial_solve_wit_9_aux :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH4 : (((Znth i p 0) - previous ) <> 0)) (PreH5 : (i < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000000000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (2 <= v)) (PreH11 : (v <= 1000000000)) (PreH12 : (1 <= i)) (PreH13 : (i <= m)) (PreH14 : (ParallelConstraintArrays m old_p old_d )) (PreH15 : (ParallelConstraintArrays m p d )) (PreH16 : (ParallelConstraintArrays m wp wd )) (PreH17 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH18 : (increasing p )) (PreH19 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH20 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH21 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH22 : (1 <= previous)) (PreH23 : (previous <= n)) (PreH24 : (1 <= value)) (PreH25 : (value <= v)) (PreH26 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH27 : (0 <= square)) (PreH28 : (square < 1000000007)) (PreH29 : (0 <= answer)) (PreH30 : (answer < 1000000007)) (PreH31 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH32 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= v) ”
  &&  “ (v < 1000000007) ”
  &&  “ (0 <= (((Znth i p 0) - previous ) - 1 )) ”
  &&  “ ((((Znth i p 0) - previous ) - 1 ) <= 1000000000) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval ) ”
  &&  “ (((Znth i p 0) - previous ) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v))) ”
  &&  “ (previous = ((@Znth Z) ((i - 1 )) (p) (0))) ”
  &&  “ (value = ((@Znth Z) ((i - 1 )) (d) (0))) ”
  &&  “ (1 <= previous) ”
  &&  “ (previous <= n) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= v) ”
  &&  “ (square = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) ) ”
  &&  “ (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) )) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_9 := count_assignments_partial_solve_wit_9_pure -> count_assignments_partial_solve_wit_9_aux.

Definition count_assignments_partial_solve_wit_10 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 1000000007) ”
  &&  “ (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval ) ”
  &&  “ (((Znth i p 0) - previous ) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v))) ”
  &&  “ (previous = ((@Znth Z) ((i - 1 )) (p) (0))) ”
  &&  “ (value = ((@Znth Z) ((i - 1 )) (d) (0))) ”
  &&  “ (1 <= previous) ”
  &&  “ (previous <= n) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= v) ”
  &&  “ (square = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) ) ”
  &&  “ (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) )) ”
  &&  (((positions + (i * sizeof(INT)))) # Int  |-> (Znth i p 0))
  **  (IntArray.missing_i positions i 0 m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_11 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < 1000000007)) (PreH3 : (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 )) (PreH4 : (0 <= retval)) (PreH5 : (retval < 1000000007)) (PreH6 : (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval )) (PreH7 : (((Znth i p 0) - previous ) <> 0)) (PreH8 : (i < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000000000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100000)) (PreH13 : (2 <= v)) (PreH14 : (v <= 1000000000)) (PreH15 : (1 <= i)) (PreH16 : (i <= m)) (PreH17 : (ParallelConstraintArrays m old_p old_d )) (PreH18 : (ParallelConstraintArrays m p d )) (PreH19 : (ParallelConstraintArrays m wp wd )) (PreH20 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH21 : (increasing p )) (PreH22 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH23 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH24 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH25 : (1 <= previous)) (PreH26 : (previous <= n)) (PreH27 : (1 <= value)) (PreH28 : (value <= v)) (PreH29 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH30 : (0 <= square)) (PreH31 : (square < 1000000007)) (PreH32 : (0 <= answer)) (PreH33 : (answer < 1000000007)) (PreH34 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH35 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= retval_2) ”
  &&  “ (retval_2 < 1000000007) ”
  &&  “ (ModularPower v (((Znth i p 0) - previous ) - 1 ) 1000000007 retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModularPower square ((Znth i p 0) - previous ) 1000000007 retval ) ”
  &&  “ (((Znth i p 0) - previous ) <> 0) ”
  &&  “ (i < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v))) ”
  &&  “ (previous = ((@Znth Z) ((i - 1 )) (p) (0))) ”
  &&  “ (value = ((@Znth Z) ((i - 1 )) (d) (0))) ”
  &&  “ (1 <= previous) ”
  &&  “ (previous <= n) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= v) ”
  &&  “ (square = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) ) ”
  &&  “ (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) )) ”
  &&  (((values + (i * sizeof(INT)))) # Int  |-> (Znth i d 0))
  **  (IntArray.missing_i values i 0 m d )
  **  (IntArray.full positions m p )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Definition count_assignments_partial_solve_wit_12 :=
forall (old_p: (@list Z)) (old_d: (@list Z)) (n: Z) (m: Z) (v: Z) (positions: Z) (values: Z) (work_positions: Z) (work_values: Z) (p: (@list Z)) (d: (@list Z)) (wp: (@list Z)) (wd: (@list Z)) (i: Z) (previous: Z) (value: Z) (square: Z) (answer: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000000000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (2 <= v)) (PreH7 : (v <= 1000000000)) (PreH8 : (1 <= i)) (PreH9 : (i <= m)) (PreH10 : (ParallelConstraintArrays m old_p old_d )) (PreH11 : (ParallelConstraintArrays m p d )) (PreH12 : (ParallelConstraintArrays m wp wd )) (PreH13 : ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) )) (PreH14 : (increasing p )) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v)))) (PreH16 : (previous = ((@Znth Z) ((i - 1 )) (p) (0)))) (PreH17 : (value = ((@Znth Z) ((i - 1 )) (d) (0)))) (PreH18 : (1 <= previous)) (PreH19 : (previous <= n)) (PreH20 : (1 <= value)) (PreH21 : (value <= v)) (PreH22 : (square = ((v * v ) % ( 1000000007 ) ))) (PreH23 : (0 <= square)) (PreH24 : (square < 1000000007)) (PreH25 : (0 <= answer)) (PreH26 : (answer < 1000000007)) (PreH27 : (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) )) (PreH28 : (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) ))),
  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
|--
  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= (n - previous )) ”
  &&  “ ((n - previous ) <= 1000000000) ”
  &&  “ (i >= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (2 <= v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= m) ”
  &&  “ (ParallelConstraintArrays m old_p old_d ) ”
  &&  “ (ParallelConstraintArrays m p d ) ”
  &&  “ (ParallelConstraintArrays m wp wd ) ”
  &&  “ ((@Permutation (Z * Z)) ((@combine Z Z) (old_p) (old_d)) ((@combine Z Z) (p) (d)) ) ”
  &&  “ (increasing p ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < m)) -> ((((1 <= ((@Znth Z) (t) (p) (0))) /\ (((@Znth Z) (t) (p) (0)) <= n)) /\ (1 <= ((@Znth Z) (t) (d) (0)))) /\ (((@Znth Z) (t) (d) (0)) <= v))) ”
  &&  “ (previous = ((@Znth Z) ((i - 1 )) (p) (0))) ”
  &&  “ (value = ((@Znth Z) ((i - 1 )) (d) (0))) ”
  &&  “ (1 <= previous) ”
  &&  “ (previous <= n) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= v) ”
  &&  “ (square = ((v * v ) % ( 1000000007 ) )) ”
  &&  “ (0 <= square) ”
  &&  “ (square < 1000000007) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 1000000007) ”
  &&  “ (UnaryConsistent ((@sublist Z) (0) (i) (p)) ((@sublist Z) (0) (i) (d)) ) ”
  &&  “ (answer = ((LostAssignmentCount (previous) (v) (((@sublist Z) (0) (i) (p))) (((@sublist Z) (0) (i) (d)))) % ( 1000000007 ) )) ”
  &&  (IntArray.full positions m p )
  **  (IntArray.full values m d )
  **  (IntArray.full work_positions m wp )
  **  (IntArray.full work_values m wd )
.

Module Type VC_Correct.

Include common_Strategy_Correct.
Include int_array_Strategy_Correct.

Axiom proof_of_mod_power_safety_wit_1 : mod_power_safety_wit_1.
Axiom proof_of_mod_power_safety_wit_2 : mod_power_safety_wit_2.
Axiom proof_of_mod_power_safety_wit_3 : mod_power_safety_wit_3.
Axiom proof_of_mod_power_safety_wit_4 : mod_power_safety_wit_4.
Axiom proof_of_mod_power_safety_wit_5 : mod_power_safety_wit_5.
Axiom proof_of_mod_power_safety_wit_6 : mod_power_safety_wit_6.
Axiom proof_of_mod_power_safety_wit_7 : mod_power_safety_wit_7.
Axiom proof_of_mod_power_safety_wit_8 : mod_power_safety_wit_8.
Axiom proof_of_mod_power_safety_wit_9 : mod_power_safety_wit_9.
Axiom proof_of_mod_power_safety_wit_10 : mod_power_safety_wit_10.
Axiom proof_of_mod_power_safety_wit_11 : mod_power_safety_wit_11.
Axiom proof_of_mod_power_safety_wit_12 : mod_power_safety_wit_12.
Axiom proof_of_mod_power_safety_wit_13 : mod_power_safety_wit_13.
Axiom proof_of_mod_power_safety_wit_14 : mod_power_safety_wit_14.
Axiom proof_of_mod_power_safety_wit_15 : mod_power_safety_wit_15.
Axiom proof_of_mod_power_safety_wit_16 : mod_power_safety_wit_16.
Axiom proof_of_mod_power_safety_wit_17 : mod_power_safety_wit_17.
Axiom proof_of_mod_power_safety_wit_18 : mod_power_safety_wit_18.
Axiom proof_of_mod_power_entail_wit_1 : mod_power_entail_wit_1.
Axiom proof_of_mod_power_entail_wit_2_1 : mod_power_entail_wit_2_1.
Axiom proof_of_mod_power_entail_wit_2_2 : mod_power_entail_wit_2_2.
Axiom proof_of_mod_power_return_wit_1 : mod_power_return_wit_1.
Axiom proof_of_merge_constraints_safety_wit_1 : merge_constraints_safety_wit_1.
Axiom proof_of_merge_constraints_safety_wit_2 : merge_constraints_safety_wit_2.
Axiom proof_of_merge_constraints_safety_wit_3 : merge_constraints_safety_wit_3.
Axiom proof_of_merge_constraints_safety_wit_4 : merge_constraints_safety_wit_4.
Axiom proof_of_merge_constraints_safety_wit_5 : merge_constraints_safety_wit_5.
Axiom proof_of_merge_constraints_safety_wit_6 : merge_constraints_safety_wit_6.
Axiom proof_of_merge_constraints_safety_wit_7 : merge_constraints_safety_wit_7.
Axiom proof_of_merge_constraints_safety_wit_8 : merge_constraints_safety_wit_8.
Axiom proof_of_merge_constraints_safety_wit_9 : merge_constraints_safety_wit_9.
Axiom proof_of_merge_constraints_safety_wit_10 : merge_constraints_safety_wit_10.
Axiom proof_of_merge_constraints_safety_wit_11 : merge_constraints_safety_wit_11.
Axiom proof_of_merge_constraints_safety_wit_12 : merge_constraints_safety_wit_12.
Axiom proof_of_merge_constraints_safety_wit_13 : merge_constraints_safety_wit_13.
Axiom proof_of_merge_constraints_safety_wit_14 : merge_constraints_safety_wit_14.
Axiom proof_of_merge_constraints_safety_wit_15 : merge_constraints_safety_wit_15.
Axiom proof_of_merge_constraints_safety_wit_16 : merge_constraints_safety_wit_16.
Axiom proof_of_merge_constraints_safety_wit_17 : merge_constraints_safety_wit_17.
Axiom proof_of_merge_constraints_entail_wit_1 : merge_constraints_entail_wit_1.
Axiom proof_of_merge_constraints_entail_wit_2_1 : merge_constraints_entail_wit_2_1.
Axiom proof_of_merge_constraints_entail_wit_2_2 : merge_constraints_entail_wit_2_2.
Axiom proof_of_merge_constraints_entail_wit_3_1 : merge_constraints_entail_wit_3_1.
Axiom proof_of_merge_constraints_entail_wit_3_2 : merge_constraints_entail_wit_3_2.
Axiom proof_of_merge_constraints_entail_wit_4 : merge_constraints_entail_wit_4.
Axiom proof_of_merge_constraints_entail_wit_5_1 : merge_constraints_entail_wit_5_1.
Axiom proof_of_merge_constraints_entail_wit_5_2 : merge_constraints_entail_wit_5_2.
Axiom proof_of_merge_constraints_entail_wit_6 : merge_constraints_entail_wit_6.
Axiom proof_of_merge_constraints_return_wit_1 : merge_constraints_return_wit_1.
Axiom proof_of_merge_constraints_partial_solve_wit_1 : merge_constraints_partial_solve_wit_1.
Axiom proof_of_merge_constraints_partial_solve_wit_2 : merge_constraints_partial_solve_wit_2.
Axiom proof_of_merge_constraints_partial_solve_wit_3 : merge_constraints_partial_solve_wit_3.
Axiom proof_of_merge_constraints_partial_solve_wit_4 : merge_constraints_partial_solve_wit_4.
Axiom proof_of_merge_constraints_partial_solve_wit_5 : merge_constraints_partial_solve_wit_5.
Axiom proof_of_merge_constraints_partial_solve_wit_6 : merge_constraints_partial_solve_wit_6.
Axiom proof_of_merge_constraints_partial_solve_wit_7 : merge_constraints_partial_solve_wit_7.
Axiom proof_of_merge_constraints_partial_solve_wit_8 : merge_constraints_partial_solve_wit_8.
Axiom proof_of_merge_constraints_partial_solve_wit_9 : merge_constraints_partial_solve_wit_9.
Axiom proof_of_merge_constraints_partial_solve_wit_10 : merge_constraints_partial_solve_wit_10.
Axiom proof_of_merge_constraints_partial_solve_wit_11 : merge_constraints_partial_solve_wit_11.
Axiom proof_of_merge_constraints_partial_solve_wit_12 : merge_constraints_partial_solve_wit_12.
Axiom proof_of_merge_constraints_partial_solve_wit_13 : merge_constraints_partial_solve_wit_13.
Axiom proof_of_merge_constraints_partial_solve_wit_14 : merge_constraints_partial_solve_wit_14.
Axiom proof_of_merge_constraints_partial_solve_wit_15 : merge_constraints_partial_solve_wit_15.
Axiom proof_of_merge_constraints_partial_solve_wit_16 : merge_constraints_partial_solve_wit_16.
Axiom proof_of_merge_constraints_partial_solve_wit_17 : merge_constraints_partial_solve_wit_17.
Axiom proof_of_merge_constraints_partial_solve_wit_18 : merge_constraints_partial_solve_wit_18.
Axiom proof_of_sort_constraints_safety_wit_1 : sort_constraints_safety_wit_1.
Axiom proof_of_sort_constraints_safety_wit_2 : sort_constraints_safety_wit_2.
Axiom proof_of_sort_constraints_safety_wit_3 : sort_constraints_safety_wit_3.
Axiom proof_of_sort_constraints_safety_wit_4 : sort_constraints_safety_wit_4.
Axiom proof_of_sort_constraints_safety_wit_5 : sort_constraints_safety_wit_5.
Axiom proof_of_sort_constraints_safety_wit_6 : sort_constraints_safety_wit_6.
Axiom proof_of_sort_constraints_safety_wit_7 : sort_constraints_safety_wit_7.
Axiom proof_of_sort_constraints_safety_wit_8 : sort_constraints_safety_wit_8.
Axiom proof_of_sort_constraints_safety_wit_9 : sort_constraints_safety_wit_9.
Axiom proof_of_sort_constraints_safety_wit_10 : sort_constraints_safety_wit_10.
Axiom proof_of_sort_constraints_safety_wit_11 : sort_constraints_safety_wit_11.
Axiom proof_of_sort_constraints_safety_wit_12 : sort_constraints_safety_wit_12.
Axiom proof_of_sort_constraints_entail_wit_1 : sort_constraints_entail_wit_1.
Axiom proof_of_sort_constraints_entail_wit_2 : sort_constraints_entail_wit_2.
Axiom proof_of_sort_constraints_entail_wit_3_1 : sort_constraints_entail_wit_3_1.
Axiom proof_of_sort_constraints_entail_wit_3_2 : sort_constraints_entail_wit_3_2.
Axiom proof_of_sort_constraints_entail_wit_3_3 : sort_constraints_entail_wit_3_3.
Axiom proof_of_sort_constraints_entail_wit_4_1 : sort_constraints_entail_wit_4_1.
Axiom proof_of_sort_constraints_entail_wit_4_2 : sort_constraints_entail_wit_4_2.
Axiom proof_of_sort_constraints_entail_wit_5 : sort_constraints_entail_wit_5.
Axiom proof_of_sort_constraints_entail_wit_6 : sort_constraints_entail_wit_6.
Axiom proof_of_sort_constraints_return_wit_1 : sort_constraints_return_wit_1.
Axiom proof_of_sort_constraints_partial_solve_wit_1_pure : sort_constraints_partial_solve_wit_1_pure.
Axiom proof_of_sort_constraints_partial_solve_wit_1 : sort_constraints_partial_solve_wit_1.
Axiom proof_of_sort_constraints_partial_solve_wit_2_pure : sort_constraints_partial_solve_wit_2_pure.
Axiom proof_of_sort_constraints_partial_solve_wit_2 : sort_constraints_partial_solve_wit_2.
Axiom proof_of_sort_constraints_partial_solve_wit_3_pure : sort_constraints_partial_solve_wit_3_pure.
Axiom proof_of_sort_constraints_partial_solve_wit_3 : sort_constraints_partial_solve_wit_3.
Axiom proof_of_sort_constraints_partial_solve_wit_4 : sort_constraints_partial_solve_wit_4.
Axiom proof_of_sort_constraints_partial_solve_wit_5 : sort_constraints_partial_solve_wit_5.
Axiom proof_of_sort_constraints_partial_solve_wit_6 : sort_constraints_partial_solve_wit_6.
Axiom proof_of_sort_constraints_partial_solve_wit_7 : sort_constraints_partial_solve_wit_7.
Axiom proof_of_count_assignments_safety_wit_1 : count_assignments_safety_wit_1.
Axiom proof_of_count_assignments_safety_wit_2 : count_assignments_safety_wit_2.
Axiom proof_of_count_assignments_safety_wit_3 : count_assignments_safety_wit_3.
Axiom proof_of_count_assignments_safety_wit_4 : count_assignments_safety_wit_4.
Axiom proof_of_count_assignments_safety_wit_5 : count_assignments_safety_wit_5.
Axiom proof_of_count_assignments_safety_wit_6 : count_assignments_safety_wit_6.
Axiom proof_of_count_assignments_safety_wit_7 : count_assignments_safety_wit_7.
Axiom proof_of_count_assignments_safety_wit_8 : count_assignments_safety_wit_8.
Axiom proof_of_count_assignments_safety_wit_9 : count_assignments_safety_wit_9.
Axiom proof_of_count_assignments_safety_wit_10 : count_assignments_safety_wit_10.
Axiom proof_of_count_assignments_safety_wit_11 : count_assignments_safety_wit_11.
Axiom proof_of_count_assignments_safety_wit_12 : count_assignments_safety_wit_12.
Axiom proof_of_count_assignments_safety_wit_13 : count_assignments_safety_wit_13.
Axiom proof_of_count_assignments_safety_wit_14 : count_assignments_safety_wit_14.
Axiom proof_of_count_assignments_safety_wit_15 : count_assignments_safety_wit_15.
Axiom proof_of_count_assignments_safety_wit_16 : count_assignments_safety_wit_16.
Axiom proof_of_count_assignments_safety_wit_17 : count_assignments_safety_wit_17.
Axiom proof_of_count_assignments_safety_wit_18 : count_assignments_safety_wit_18.
Axiom proof_of_count_assignments_safety_wit_19 : count_assignments_safety_wit_19.
Axiom proof_of_count_assignments_safety_wit_20 : count_assignments_safety_wit_20.
Axiom proof_of_count_assignments_safety_wit_21 : count_assignments_safety_wit_21.
Axiom proof_of_count_assignments_safety_wit_22 : count_assignments_safety_wit_22.
Axiom proof_of_count_assignments_safety_wit_23 : count_assignments_safety_wit_23.
Axiom proof_of_count_assignments_safety_wit_24 : count_assignments_safety_wit_24.
Axiom proof_of_count_assignments_safety_wit_25 : count_assignments_safety_wit_25.
Axiom proof_of_count_assignments_safety_wit_26 : count_assignments_safety_wit_26.
Axiom proof_of_count_assignments_safety_wit_27 : count_assignments_safety_wit_27.
Axiom proof_of_count_assignments_safety_wit_28 : count_assignments_safety_wit_28.
Axiom proof_of_count_assignments_safety_wit_29 : count_assignments_safety_wit_29.
Axiom proof_of_count_assignments_safety_wit_30 : count_assignments_safety_wit_30.
Axiom proof_of_count_assignments_safety_wit_31 : count_assignments_safety_wit_31.
Axiom proof_of_count_assignments_safety_wit_32 : count_assignments_safety_wit_32.
Axiom proof_of_count_assignments_safety_wit_33 : count_assignments_safety_wit_33.
Axiom proof_of_count_assignments_safety_wit_34 : count_assignments_safety_wit_34.
Axiom proof_of_count_assignments_safety_wit_35 : count_assignments_safety_wit_35.
Axiom proof_of_count_assignments_entail_wit_1 : count_assignments_entail_wit_1.
Axiom proof_of_count_assignments_entail_wit_2_1 : count_assignments_entail_wit_2_1.
Axiom proof_of_count_assignments_entail_wit_2_2 : count_assignments_entail_wit_2_2.
Axiom proof_of_count_assignments_return_wit_1 : count_assignments_return_wit_1.
Axiom proof_of_count_assignments_return_wit_2 : count_assignments_return_wit_2.
Axiom proof_of_count_assignments_partial_solve_wit_1 : count_assignments_partial_solve_wit_1.
Axiom proof_of_count_assignments_partial_solve_wit_2 : count_assignments_partial_solve_wit_2.
Axiom proof_of_count_assignments_partial_solve_wit_3_pure : count_assignments_partial_solve_wit_3_pure.
Axiom proof_of_count_assignments_partial_solve_wit_3 : count_assignments_partial_solve_wit_3.
Axiom proof_of_count_assignments_partial_solve_wit_4 : count_assignments_partial_solve_wit_4.
Axiom proof_of_count_assignments_partial_solve_wit_5 : count_assignments_partial_solve_wit_5.
Axiom proof_of_count_assignments_partial_solve_wit_6 : count_assignments_partial_solve_wit_6.
Axiom proof_of_count_assignments_partial_solve_wit_7 : count_assignments_partial_solve_wit_7.
Axiom proof_of_count_assignments_partial_solve_wit_8_pure : count_assignments_partial_solve_wit_8_pure.
Axiom proof_of_count_assignments_partial_solve_wit_8 : count_assignments_partial_solve_wit_8.
Axiom proof_of_count_assignments_partial_solve_wit_9_pure : count_assignments_partial_solve_wit_9_pure.
Axiom proof_of_count_assignments_partial_solve_wit_9 : count_assignments_partial_solve_wit_9.
Axiom proof_of_count_assignments_partial_solve_wit_10 : count_assignments_partial_solve_wit_10.
Axiom proof_of_count_assignments_partial_solve_wit_11 : count_assignments_partial_solve_wit_11.
Axiom proof_of_count_assignments_partial_solve_wit_12 : count_assignments_partial_solve_wit_12.

End VC_Correct.
