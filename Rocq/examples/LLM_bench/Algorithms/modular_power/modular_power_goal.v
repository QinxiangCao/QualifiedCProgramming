From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.modular_power.modular_power_lib.
Local Open Scope sac.

Module Specs.
Module modular_power.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as modulus))) =>
  (“ (0 <= a) ”
  &&  “ (a < modulus) ”
  &&  “ (0 <= b) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 100000) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as modulus))) retval =>
  (“ (ModularPower a b modulus retval ) ”
  &&  emp))
  F.
End modular_power.
End Specs.

Module FnPtrSpec.
Module modular_power.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_power" ) ) Specs.modular_power.default.
End modular_power.
End FnPtrSpec.

(*----- Function modular_power -----*)

Definition modular_power_safety_wit_1 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (0 <= a)) (PreH2 : (a < modulus)) (PreH3 : (0 <= b)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 100000)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition modular_power_safety_wit_2 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : (2 <= modulus)) (PreH2 : (modulus <= 100000)) (PreH3 : (0 <= a_2)) (PreH4 : (a_2 < modulus)) (PreH5 : (0 <= b_2)) (PreH6 : (0 <= result)) (PreH7 : (result < modulus)) (PreH8 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition modular_power_safety_wit_3 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : (b_2 > 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : (0 <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : (0 <= b_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((b_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_power_safety_wit_4 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : (b_2 > 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : (0 <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : (0 <= b_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_power_safety_wit_5 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : (b_2 > 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : (0 <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : (0 <= b_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition modular_power_safety_wit_6 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (((result * a_2 ) <> (INT64_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_power_safety_wit_7 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((result * a_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (result * a_2 )) ”
.

Definition modular_power_safety_wit_8 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)))
|--
  “ (((a_2 * a_2 ) <> (INT64_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_power_safety_wit_9 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)))
|--
  “ ((a_2 * a_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (a_2 * a_2 )) ”
.

Definition modular_power_safety_wit_10 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (((a_2 * a_2 ) <> (INT64_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_power_safety_wit_11 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((a_2 * a_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (a_2 * a_2 )) ”
.

Definition modular_power_safety_wit_12 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)))
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)))
|--
  “ ((b_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_power_safety_wit_13 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)))
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_power_safety_wit_14 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)))
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((b_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_power_safety_wit_15 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "a" ) )) # Int  |-> (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)))
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_power_entail_wit_1 :=
(
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (0 <= a)) (PreH2 : (a < modulus)) (PreH3 : (0 <= b)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 100000)),
  TT && emp 
|--
  “ (2 <= modulus) ”
  &&  “ (modulus <= 100000) ”
  &&  “ (0 <= a) ”
  &&  “ (a < modulus) ”
  &&  “ (0 <= b) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < modulus) ”
  &&  “ (ModularPowerProgress a b modulus a b 1 ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (0 <= a)) (PreH2 : (a < modulus)) (PreH3 : (0 <= b)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 100000)),
  TT && emp 
|--
  “ (ModularPowerProgress a b modulus a b 1 ) ”
  &&  emp
).

Definition modular_power_entail_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (0 <= a)) (PreH2 : (a < modulus)) (PreH3 : (0 <= b)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 100000)),
  (ModularPowerProgress a b modulus a b 1 )
.

Definition modular_power_entail_wit_2_1 :=
(
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  TT && emp 
|--
  “ (2 <= modulus) ”
  &&  “ (modulus <= 100000) ”
  &&  “ (0 <= (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32))) ”
  &&  “ ((signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) < modulus) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  “ (0 <= (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32))) ”
  &&  “ ((signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)) < modulus) ”
  &&  “ (ModularPowerProgress a b modulus (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) (b_2 ÷ 2 ) (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)) ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  TT && emp 
|--
  “ (ModularPowerProgress a b modulus (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) (b_2 ÷ 2 ) (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)) ) ”
  &&  “ ((signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)) < modulus) ”
  &&  “ (0 <= (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32))) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  “ ((signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) < modulus) ”
  &&  “ (0 <= (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32))) ”
  &&  emp
).

Definition modular_power_entail_wit_2_1_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  (ModularPowerProgress a b modulus (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) (b_2 ÷ 2 ) (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)) )
.

Definition modular_power_entail_wit_2_1_split_goal_2 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)) < modulus)
.

Definition modular_power_entail_wit_2_1_split_goal_3 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  (0 <= (signed_last_nbits (((result * a_2 ) % ( modulus ) )) (32)))
.

Definition modular_power_entail_wit_2_1_split_goal_4 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  (0 <= (b_2 ÷ 2 ))
.

Definition modular_power_entail_wit_2_1_split_goal_5 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) < modulus)
.

Definition modular_power_entail_wit_2_1_split_goal_6 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  (0 <= (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)))
.

Definition modular_power_entail_wit_2_2 :=
(
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  TT && emp 
|--
  “ (2 <= modulus) ”
  &&  “ (modulus <= 100000) ”
  &&  “ (0 <= (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32))) ”
  &&  “ ((signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) < modulus) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  “ (0 <= result) ”
  &&  “ (result < modulus) ”
  &&  “ (ModularPowerProgress a b modulus (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) (b_2 ÷ 2 ) result ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  TT && emp 
|--
  “ (ModularPowerProgress a b modulus (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) (b_2 ÷ 2 ) result ) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  “ ((signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) < modulus) ”
  &&  “ (0 <= (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32))) ”
  &&  emp
).

Definition modular_power_entail_wit_2_2_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  (ModularPowerProgress a b modulus (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) (b_2 ÷ 2 ) result )
.

Definition modular_power_entail_wit_2_2_split_goal_2 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  (0 <= (b_2 ÷ 2 ))
.

Definition modular_power_entail_wit_2_2_split_goal_3 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  ((signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)) < modulus)
.

Definition modular_power_entail_wit_2_2_split_goal_4 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 100000)) (PreH5 : (0 <= a_2)) (PreH6 : (a_2 < modulus)) (PreH7 : (0 <= b_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  (0 <= (signed_last_nbits (((a_2 * a_2 ) % ( modulus ) )) (32)))
.

Definition modular_power_return_wit_1 :=
(
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : (0 <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : (0 <= b_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  TT && emp 
|--
  “ (ModularPower a b modulus result ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : (0 <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : (0 <= b_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  TT && emp 
|--
  “ (ModularPower a b modulus result ) ”
  &&  emp
).

Definition modular_power_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z) (a_2: Z) (b_2: Z) (result: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 100000)) (PreH4 : (0 <= a_2)) (PreH5 : (a_2 < modulus)) (PreH6 : (0 <= b_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (ModularPowerProgress a b modulus a_2 b_2 result )),
  (ModularPower a b modulus result )
.

Module Type VC_Correct.


Axiom proof_of_modular_power_safety_wit_1 : modular_power_safety_wit_1.
Axiom proof_of_modular_power_safety_wit_2 : modular_power_safety_wit_2.
Axiom proof_of_modular_power_safety_wit_3 : modular_power_safety_wit_3.
Axiom proof_of_modular_power_safety_wit_4 : modular_power_safety_wit_4.
Axiom proof_of_modular_power_safety_wit_5 : modular_power_safety_wit_5.
Axiom proof_of_modular_power_safety_wit_6 : modular_power_safety_wit_6.
Axiom proof_of_modular_power_safety_wit_7 : modular_power_safety_wit_7.
Axiom proof_of_modular_power_safety_wit_8 : modular_power_safety_wit_8.
Axiom proof_of_modular_power_safety_wit_9 : modular_power_safety_wit_9.
Axiom proof_of_modular_power_safety_wit_10 : modular_power_safety_wit_10.
Axiom proof_of_modular_power_safety_wit_11 : modular_power_safety_wit_11.
Axiom proof_of_modular_power_safety_wit_12 : modular_power_safety_wit_12.
Axiom proof_of_modular_power_safety_wit_13 : modular_power_safety_wit_13.
Axiom proof_of_modular_power_safety_wit_14 : modular_power_safety_wit_14.
Axiom proof_of_modular_power_safety_wit_15 : modular_power_safety_wit_15.
Axiom proof_of_modular_power_entail_wit_1 : modular_power_entail_wit_1.
Axiom proof_of_modular_power_entail_wit_2_1 : modular_power_entail_wit_2_1.
Axiom proof_of_modular_power_entail_wit_2_2 : modular_power_entail_wit_2_2.
Axiom proof_of_modular_power_return_wit_1 : modular_power_return_wit_1.

End VC_Correct.
