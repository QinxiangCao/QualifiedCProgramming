From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.simple_arith.test_prime_lib.
Local Open Scope sac.

Module Specs.
Module test_prime_sqrt.
Definition default : naive_C_Rules.Spec ([u32], i32)%ctype :=
  fun F =>
HoareFun ([u32], i32)%ctype
  (fun x =>
  (“ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  emp))
  (fun x retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((prime x )) ”
  &&  emp)
  (“ (retval = 1) ”
  &&  “ (prime x ) ”
  &&  emp)))
  F.
End test_prime_sqrt.
Module test_prime.
Definition default : naive_C_Rules.Spec ([u32], i32)%ctype :=
  fun F =>
HoareFun ([u32], i32)%ctype
  (fun x =>
  (“ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  emp))
  (fun x retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((prime x )) ”
  &&  emp)
  (“ (retval = 1) ”
  &&  “ (prime x ) ”
  &&  emp)))
  F.
End test_prime.
End Specs.

Module FnPtrSpec.
Module test_prime_sqrt.
Definition default : Assertion :=
  func_ptr_spec ( &( "test_prime_sqrt" ) ) Specs.test_prime_sqrt.default.
End test_prime_sqrt.
Module test_prime.
Definition default : Assertion :=
  func_ptr_spec ( &( "test_prime" ) ) Specs.test_prime.default.
End test_prime.
End FnPtrSpec.

(*----- Function test_prime -----*)

Definition test_prime_safety_wit_1 :=
forall (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 1000000000)),
  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition test_prime_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_prime_safety_wit_3 :=
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition test_prime_safety_wit_4 :=
forall (x: Z) (d: Z)  (PreH1 : (d < x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (d <> 0) ”
.

Definition test_prime_safety_wit_5 :=
forall (x: Z) (d: Z)  (PreH1 : (d < x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_prime_safety_wit_6 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_prime_safety_wit_7 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition test_prime_safety_wit_8 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_prime_safety_wit_9 :=
forall (x: Z) (d: Z)  (PreH1 : (d >= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_prime_entail_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  TT && emp 
|--
  “ (2 <= 2) ”
  &&  “ (2 <= x) ”
  &&  “ (2 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ ~((HasFactorBetween x 2 2 )) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  TT && emp 
|--
  “ ~((HasFactorBetween x 2 2 )) ”
  &&  emp
).

Definition test_prime_entail_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  ~((HasFactorBetween x 2 2 ))
.

Definition test_prime_entail_wit_2 :=
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ (2 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= x) ”
  &&  “ (2 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ ~((HasFactorBetween x 2 (d + 1 ) )) ”
  &&  emp
) \/
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ ~((HasFactorBetween x 2 (d + 1 ) )) ”
  &&  emp
).

Definition test_prime_entail_wit_2_split_goal_1 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ~((HasFactorBetween x 2 (d + 1 ) ))
.

Definition test_prime_return_wit_1 :=
(
forall (x: Z) (d: Z)  (PreH1 : (d >= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (prime x ) ”
  &&  emp
) \/
(
forall (x: Z) (d: Z)  (PreH1 : (d >= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ (prime x ) ”
  &&  emp
).

Definition test_prime_return_wit_1_split_goal_1 :=
forall (x: Z) (d: Z)  (PreH1 : (d >= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= x)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  (prime x )
.

Definition test_prime_return_wit_2 :=
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((prime x )) ”
  &&  emp
) \/
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ ~((prime x )) ”
  &&  emp
).

Definition test_prime_return_wit_2_split_goal_1 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : (d < x)) (PreH3 : (2 <= d)) (PreH4 : (d <= x)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ~((prime x ))
.

Definition test_prime_return_wit_3 :=
(
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((prime x )) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  TT && emp 
|--
  “ ~((prime x )) ”
  &&  emp
).

Definition test_prime_return_wit_3_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  ~((prime x ))
.

(*----- Function test_prime_sqrt -----*)

Definition test_prime_sqrt_safety_wit_1 :=
forall (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 1000000000)),
  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition test_prime_sqrt_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_prime_sqrt_safety_wit_3 :=
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition test_prime_sqrt_safety_wit_4 :=
forall (x: Z) (d: Z)  (PreH1 : (2 <= d)) (PreH2 : (d <= 31624)) (PreH3 : (2 <= x)) (PreH4 : (x <= 1000000000)) (PreH5 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((d * d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d * d )) ”
.

Definition test_prime_sqrt_safety_wit_5 :=
forall (x: Z) (d: Z)  (PreH1 : ((d * d ) <= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (d <> 0) ”
.

Definition test_prime_sqrt_safety_wit_6 :=
forall (x: Z) (d: Z)  (PreH1 : ((d * d ) <= x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_prime_sqrt_safety_wit_7 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : ((d * d ) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_prime_sqrt_safety_wit_8 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition test_prime_sqrt_safety_wit_9 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_prime_sqrt_safety_wit_10 :=
forall (x: Z) (d: Z)  (PreH1 : ((d * d ) > x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_prime_sqrt_entail_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  TT && emp 
|--
  “ (2 <= 2) ”
  &&  “ (2 <= 31624) ”
  &&  “ (2 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ ~((HasFactorBetween x 2 2 )) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  TT && emp 
|--
  “ ~((HasFactorBetween x 2 2 )) ”
  &&  emp
).

Definition test_prime_sqrt_entail_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  ~((HasFactorBetween x 2 2 ))
.

Definition test_prime_sqrt_entail_wit_2 :=
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ (2 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 31624) ”
  &&  “ (2 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ ~((HasFactorBetween x 2 (d + 1 ) )) ”
  &&  emp
) \/
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ ~((HasFactorBetween x 2 (d + 1 ) )) ”
  &&  emp
).

Definition test_prime_sqrt_entail_wit_2_split_goal_1 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : ((d * d ) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ~((HasFactorBetween x 2 (d + 1 ) ))
.

Definition test_prime_sqrt_return_wit_1 :=
(
forall (x: Z) (d: Z)  (PreH1 : ((d * d ) > x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (prime x ) ”
  &&  emp
) \/
(
forall (x: Z) (d: Z)  (PreH1 : ((d * d ) > x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ (prime x ) ”
  &&  emp
).

Definition test_prime_sqrt_return_wit_1_split_goal_1 :=
forall (x: Z) (d: Z)  (PreH1 : ((d * d ) > x)) (PreH2 : (2 <= d)) (PreH3 : (d <= 31624)) (PreH4 : (2 <= x)) (PreH5 : (x <= 1000000000)) (PreH6 : ~((HasFactorBetween x 2 d ))),
  (prime x )
.

Definition test_prime_sqrt_return_wit_2 :=
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : ((d * d ) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((prime x )) ”
  &&  emp
) \/
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : ((d * d ) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  TT && emp 
|--
  “ ~((prime x )) ”
  &&  emp
).

Definition test_prime_sqrt_return_wit_2_split_goal_1 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : ((d * d ) <= x)) (PreH3 : (2 <= d)) (PreH4 : (d <= 31624)) (PreH5 : (2 <= x)) (PreH6 : (x <= 1000000000)) (PreH7 : ~((HasFactorBetween x 2 d ))),
  ~((prime x ))
.

Definition test_prime_sqrt_return_wit_3 :=
(
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((prime x )) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  TT && emp 
|--
  “ ~((prime x )) ”
  &&  emp
).

Definition test_prime_sqrt_return_wit_3_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 1000000000)),
  ~((prime x ))
.

Module Type VC_Correct.


Axiom proof_of_test_prime_safety_wit_1 : test_prime_safety_wit_1.
Axiom proof_of_test_prime_safety_wit_2 : test_prime_safety_wit_2.
Axiom proof_of_test_prime_safety_wit_3 : test_prime_safety_wit_3.
Axiom proof_of_test_prime_safety_wit_4 : test_prime_safety_wit_4.
Axiom proof_of_test_prime_safety_wit_5 : test_prime_safety_wit_5.
Axiom proof_of_test_prime_safety_wit_6 : test_prime_safety_wit_6.
Axiom proof_of_test_prime_safety_wit_7 : test_prime_safety_wit_7.
Axiom proof_of_test_prime_safety_wit_8 : test_prime_safety_wit_8.
Axiom proof_of_test_prime_safety_wit_9 : test_prime_safety_wit_9.
Axiom proof_of_test_prime_entail_wit_1 : test_prime_entail_wit_1.
Axiom proof_of_test_prime_entail_wit_2 : test_prime_entail_wit_2.
Axiom proof_of_test_prime_return_wit_1 : test_prime_return_wit_1.
Axiom proof_of_test_prime_return_wit_2 : test_prime_return_wit_2.
Axiom proof_of_test_prime_return_wit_3 : test_prime_return_wit_3.
Axiom proof_of_test_prime_sqrt_safety_wit_1 : test_prime_sqrt_safety_wit_1.
Axiom proof_of_test_prime_sqrt_safety_wit_2 : test_prime_sqrt_safety_wit_2.
Axiom proof_of_test_prime_sqrt_safety_wit_3 : test_prime_sqrt_safety_wit_3.
Axiom proof_of_test_prime_sqrt_safety_wit_4 : test_prime_sqrt_safety_wit_4.
Axiom proof_of_test_prime_sqrt_safety_wit_5 : test_prime_sqrt_safety_wit_5.
Axiom proof_of_test_prime_sqrt_safety_wit_6 : test_prime_sqrt_safety_wit_6.
Axiom proof_of_test_prime_sqrt_safety_wit_7 : test_prime_sqrt_safety_wit_7.
Axiom proof_of_test_prime_sqrt_safety_wit_8 : test_prime_sqrt_safety_wit_8.
Axiom proof_of_test_prime_sqrt_safety_wit_9 : test_prime_sqrt_safety_wit_9.
Axiom proof_of_test_prime_sqrt_safety_wit_10 : test_prime_sqrt_safety_wit_10.
Axiom proof_of_test_prime_sqrt_entail_wit_1 : test_prime_sqrt_entail_wit_1.
Axiom proof_of_test_prime_sqrt_entail_wit_2 : test_prime_sqrt_entail_wit_2.
Axiom proof_of_test_prime_sqrt_return_wit_1 : test_prime_sqrt_return_wit_1.
Axiom proof_of_test_prime_sqrt_return_wit_2 : test_prime_sqrt_return_wit_2.
Axiom proof_of_test_prime_sqrt_return_wit_3 : test_prime_sqrt_return_wit_3.

End VC_Correct.
