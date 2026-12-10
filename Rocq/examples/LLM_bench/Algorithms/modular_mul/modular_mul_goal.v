From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_lib.
Local Open Scope sac.

Module Specs.
Module modular_mul.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as modulus))) =>
  (“ ((0 - modulus ) < a) ”
  &&  “ (a < modulus) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (0 < modulus) ”
  &&  “ ((modulus * 2 ) <= INT_MAX) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as modulus))) retval =>
  (“ (ModularMul a b modulus retval ) ”
  &&  emp))
  F.
End modular_mul.
End Specs.

Module FnPtrSpec.
Module modular_mul.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_mul" ) ) Specs.modular_mul.default.
End modular_mul.
End FnPtrSpec.

(*----- Function modular_mul -----*)

Definition modular_mul_safety_wit_1 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : ((0 - modulus ) < a)) (PreH2 : (a < modulus)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : (0 < modulus)) (PreH6 : ((modulus * 2 ) <= INT_MAX)),
  ((( &( "res" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition modular_mul_safety_wit_2 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : ((0 - modulus ) < a)) (PreH2 : (a < modulus)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : (0 < modulus)) (PreH6 : ((modulus * 2 ) <= INT_MAX)),
  ((( &( "flag" ) )) # Int  |->_)
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition modular_mul_safety_wit_3 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : ((0 - modulus ) < a)) (PreH2 : (a < modulus)) (PreH3 : (INT_MIN < b)) (PreH4 : (b <= INT_MAX)) (PreH5 : (0 < modulus)) (PreH6 : ((modulus * 2 ) <= INT_MAX)),
  ((( &( "flag" ) )) # Int  |-> 1)
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition modular_mul_safety_wit_4 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (b < 0)) (PreH2 : ((0 - modulus ) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (0 < modulus)) (PreH7 : ((modulus * 2 ) <= INT_MAX)),
  ((( &( "flag" ) )) # Int  |-> 1)
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (b <> (INT_MIN)) ”
.

Definition modular_mul_safety_wit_5 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (b < 0)) (PreH2 : ((0 - modulus ) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (0 < modulus)) (PreH7 : ((modulus * 2 ) <= INT_MAX)),
  ((( &( "flag" ) )) # Int  |-> 1)
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> (-b))
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition modular_mul_safety_wit_6 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (b < 0)) (PreH2 : ((0 - modulus ) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (0 < modulus)) (PreH7 : ((modulus * 2 ) <= INT_MAX)),
  ((( &( "flag" ) )) # Int  |-> 1)
  **  ((( &( "res" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> (-b))
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition modular_mul_safety_wit_7 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (0 < modulus)) (PreH2 : ((modulus * 2 ) <= INT_MAX)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= INT_MAX)) (PreH5 : (flag = (0 - 1 ))) (PreH6 : ((0 - modulus ) < a_2)) (PreH7 : (a_2 < modulus)) (PreH8 : ((0 - modulus ) < res)) (PreH9 : (res < modulus)) (PreH10 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition modular_mul_safety_wit_8 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (0 < modulus)) (PreH2 : ((modulus * 2 ) <= INT_MAX)) (PreH3 : (0 <= b_2)) (PreH4 : (b_2 <= INT_MAX)) (PreH5 : (flag = 1)) (PreH6 : ((0 - modulus ) < a_2)) (PreH7 : (a_2 < modulus)) (PreH8 : ((0 - modulus ) < res)) (PreH9 : (res < modulus)) (PreH10 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition modular_mul_safety_wit_9 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 > 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((b_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_mul_safety_wit_10 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 > 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = (0 - 1 ))) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((b_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_mul_safety_wit_11 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 > 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = (0 - 1 ))) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_mul_safety_wit_12 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 > 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_mul_safety_wit_13 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 > 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = (0 - 1 ))) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition modular_mul_safety_wit_14 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 > 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition modular_mul_safety_wit_15 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (((res + a_2 ) <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_mul_safety_wit_16 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((res + a_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (res + a_2 )) ”
.

Definition modular_mul_safety_wit_17 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (((res + a_2 ) <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_mul_safety_wit_18 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((res + a_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (res + a_2 )) ”
.

Definition modular_mul_safety_wit_19 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> ((res + a_2 ) % ( modulus ) ))
|--
  “ ((b_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_mul_safety_wit_20 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> ((res + a_2 ) % ( modulus ) ))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_mul_safety_wit_21 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> ((res + a_2 ) % ( modulus ) ))
|--
  “ ((b_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_mul_safety_wit_22 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> ((res + a_2 ) % ( modulus ) ))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_mul_safety_wit_23 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((b_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_mul_safety_wit_24 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_mul_safety_wit_25 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((b_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_mul_safety_wit_26 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_mul_safety_wit_27 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> (b_2 ÷ 2 ))
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> ((res + a_2 ) % ( modulus ) ))
|--
  “ (((a_2 + a_2 ) <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_mul_safety_wit_28 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> (b_2 ÷ 2 ))
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> ((res + a_2 ) % ( modulus ) ))
|--
  “ ((a_2 + a_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a_2 + a_2 )) ”
.

Definition modular_mul_safety_wit_29 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> (b_2 ÷ 2 ))
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> ((res + a_2 ) % ( modulus ) ))
|--
  “ (((a_2 + a_2 ) <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_mul_safety_wit_30 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> (b_2 ÷ 2 ))
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> ((res + a_2 ) % ( modulus ) ))
|--
  “ ((a_2 + a_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a_2 + a_2 )) ”
.

Definition modular_mul_safety_wit_31 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> (b_2 ÷ 2 ))
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (((a_2 + a_2 ) <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_mul_safety_wit_32 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> (b_2 ÷ 2 ))
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((a_2 + a_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a_2 + a_2 )) ”
.

Definition modular_mul_safety_wit_33 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> (b_2 ÷ 2 ))
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ (((a_2 + a_2 ) <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_mul_safety_wit_34 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> (b_2 ÷ 2 ))
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((a_2 + a_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a_2 + a_2 )) ”
.

Definition modular_mul_safety_wit_35 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((res * flag ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (res * flag )) ”
.

Definition modular_mul_safety_wit_36 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = (0 - 1 ))) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "b" ) )) # Int  |-> b_2)
  **  ((( &( "flag" ) )) # Int  |-> flag)
  **  ((( &( "a" ) )) # Int  |-> a_2)
  **  ((( &( "res" ) )) # Int  |-> res)
|--
  “ ((res * flag ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (res * flag )) ”
.

Definition modular_mul_entail_wit_1_1 :=
(
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (b < 0)) (PreH2 : ((0 - modulus ) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (0 < modulus)) (PreH7 : ((modulus * 2 ) <= INT_MAX)),
  TT && emp 
|--
  “ (0 < modulus) ”
  &&  “ ((modulus * 2 ) <= INT_MAX) ”
  &&  “ (0 <= (-b)) ”
  &&  “ ((-b) <= INT_MAX) ”
  &&  “ ((-1) = (0 - 1 )) ”
  &&  “ ((0 - modulus ) < a) ”
  &&  “ (a < modulus) ”
  &&  “ ((0 - modulus ) < 0) ”
  &&  “ (0 < modulus) ”
  &&  “ (ModularMulProgress a b modulus a (-b) 0 (-1) ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (b < 0)) (PreH2 : ((0 - modulus ) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (0 < modulus)) (PreH7 : ((modulus * 2 ) <= INT_MAX)),
  TT && emp 
|--
  “ (ModularMulProgress a b modulus a (-b) 0 (-1) ) ”
  &&  emp
).

Definition modular_mul_entail_wit_1_1_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (b < 0)) (PreH2 : ((0 - modulus ) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (0 < modulus)) (PreH7 : ((modulus * 2 ) <= INT_MAX)),
  (ModularMulProgress a b modulus a (-b) 0 (-1) )
.

Definition modular_mul_entail_wit_1_2 :=
(
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (b >= 0)) (PreH2 : ((0 - modulus ) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (0 < modulus)) (PreH7 : ((modulus * 2 ) <= INT_MAX)),
  TT && emp 
|--
  “ (0 < modulus) ”
  &&  “ ((modulus * 2 ) <= INT_MAX) ”
  &&  “ (0 <= b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (1 = 1) ”
  &&  “ ((0 - modulus ) < a) ”
  &&  “ (a < modulus) ”
  &&  “ ((0 - modulus ) < 0) ”
  &&  “ (0 < modulus) ”
  &&  “ (ModularMulProgress a b modulus a b 0 1 ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (b >= 0)) (PreH2 : ((0 - modulus ) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (0 < modulus)) (PreH7 : ((modulus * 2 ) <= INT_MAX)),
  TT && emp 
|--
  “ (ModularMulProgress a b modulus a b 0 1 ) ”
  &&  emp
).

Definition modular_mul_entail_wit_1_2_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z)  (PreH1 : (b >= 0)) (PreH2 : ((0 - modulus ) < a)) (PreH3 : (a < modulus)) (PreH4 : (INT_MIN < b)) (PreH5 : (b <= INT_MAX)) (PreH6 : (0 < modulus)) (PreH7 : ((modulus * 2 ) <= INT_MAX)),
  (ModularMulProgress a b modulus a b 0 1 )
.

Definition modular_mul_entail_wit_2_1 :=
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (0 < modulus) ”
  &&  “ ((modulus * 2 ) <= INT_MAX) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  “ ((b_2 ÷ 2 ) <= INT_MAX) ”
  &&  “ (flag = (0 - 1 )) ”
  &&  “ ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) )) ”
  &&  “ (((a_2 + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < ((res + a_2 ) % ( modulus ) )) ”
  &&  “ (((res + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) ((res + a_2 ) % ( modulus ) ) flag ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) ((res + a_2 ) % ( modulus ) ) (0 - 1 ) ) ”
  &&  “ (((res + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < ((res + a_2 ) % ( modulus ) )) ”
  &&  “ (((a_2 + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) )) ”
  &&  “ ((b_2 ÷ 2 ) <= INT_MAX) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  emp
).

Definition modular_mul_entail_wit_2_1_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) ((res + a_2 ) % ( modulus ) ) (0 - 1 ) )
.

Definition modular_mul_entail_wit_2_1_split_goal_2 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (((res + a_2 ) % ( modulus ) ) < modulus)
.

Definition modular_mul_entail_wit_2_1_split_goal_3 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((0 - modulus ) < ((res + a_2 ) % ( modulus ) ))
.

Definition modular_mul_entail_wit_2_1_split_goal_4 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (((a_2 + a_2 ) % ( modulus ) ) < modulus)
.

Definition modular_mul_entail_wit_2_1_split_goal_5 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) ))
.

Definition modular_mul_entail_wit_2_1_split_goal_6 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((b_2 ÷ 2 ) <= INT_MAX)
.

Definition modular_mul_entail_wit_2_1_split_goal_7 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (0 <= (b_2 ÷ 2 ))
.

Definition modular_mul_entail_wit_2_2 :=
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (0 < modulus) ”
  &&  “ ((modulus * 2 ) <= INT_MAX) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  “ ((b_2 ÷ 2 ) <= INT_MAX) ”
  &&  “ (flag = 1) ”
  &&  “ ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) )) ”
  &&  “ (((a_2 + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < ((res + a_2 ) % ( modulus ) )) ”
  &&  “ (((res + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) ((res + a_2 ) % ( modulus ) ) flag ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) ((res + a_2 ) % ( modulus ) ) 1 ) ”
  &&  “ (((res + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < ((res + a_2 ) % ( modulus ) )) ”
  &&  “ (((a_2 + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) )) ”
  &&  “ ((b_2 ÷ 2 ) <= INT_MAX) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  emp
).

Definition modular_mul_entail_wit_2_2_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) ((res + a_2 ) % ( modulus ) ) 1 )
.

Definition modular_mul_entail_wit_2_2_split_goal_2 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (((res + a_2 ) % ( modulus ) ) < modulus)
.

Definition modular_mul_entail_wit_2_2_split_goal_3 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((0 - modulus ) < ((res + a_2 ) % ( modulus ) ))
.

Definition modular_mul_entail_wit_2_2_split_goal_4 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (((a_2 + a_2 ) % ( modulus ) ) < modulus)
.

Definition modular_mul_entail_wit_2_2_split_goal_5 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) ))
.

Definition modular_mul_entail_wit_2_2_split_goal_6 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((b_2 ÷ 2 ) <= INT_MAX)
.

Definition modular_mul_entail_wit_2_2_split_goal_7 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) = 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (0 <= (b_2 ÷ 2 ))
.

Definition modular_mul_entail_wit_2_3 :=
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (0 < modulus) ”
  &&  “ ((modulus * 2 ) <= INT_MAX) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  “ ((b_2 ÷ 2 ) <= INT_MAX) ”
  &&  “ (flag = (0 - 1 )) ”
  &&  “ ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) )) ”
  &&  “ (((a_2 + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < res) ”
  &&  “ (res < modulus) ”
  &&  “ (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) res flag ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) res (0 - 1 ) ) ”
  &&  “ (((a_2 + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) )) ”
  &&  “ ((b_2 ÷ 2 ) <= INT_MAX) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  emp
).

Definition modular_mul_entail_wit_2_3_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) res (0 - 1 ) )
.

Definition modular_mul_entail_wit_2_3_split_goal_2 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (((a_2 + a_2 ) % ( modulus ) ) < modulus)
.

Definition modular_mul_entail_wit_2_3_split_goal_3 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) ))
.

Definition modular_mul_entail_wit_2_3_split_goal_4 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((b_2 ÷ 2 ) <= INT_MAX)
.

Definition modular_mul_entail_wit_2_3_split_goal_5 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = (0 - 1 ))) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (0 <= (b_2 ÷ 2 ))
.

Definition modular_mul_entail_wit_2_4 :=
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (0 < modulus) ”
  &&  “ ((modulus * 2 ) <= INT_MAX) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  “ ((b_2 ÷ 2 ) <= INT_MAX) ”
  &&  “ (flag = 1) ”
  &&  “ ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) )) ”
  &&  “ (((a_2 + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < res) ”
  &&  “ (res < modulus) ”
  &&  “ (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) res flag ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) res 1 ) ”
  &&  “ (((a_2 + a_2 ) % ( modulus ) ) < modulus) ”
  &&  “ ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) )) ”
  &&  “ ((b_2 ÷ 2 ) <= INT_MAX) ”
  &&  “ (0 <= (b_2 ÷ 2 )) ”
  &&  emp
).

Definition modular_mul_entail_wit_2_4_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (ModularMulProgress a b modulus ((a_2 + a_2 ) % ( modulus ) ) (b_2 ÷ 2 ) res 1 )
.

Definition modular_mul_entail_wit_2_4_split_goal_2 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (((a_2 + a_2 ) % ( modulus ) ) < modulus)
.

Definition modular_mul_entail_wit_2_4_split_goal_3 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((0 - modulus ) < ((a_2 + a_2 ) % ( modulus ) ))
.

Definition modular_mul_entail_wit_2_4_split_goal_4 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  ((b_2 ÷ 2 ) <= INT_MAX)
.

Definition modular_mul_entail_wit_2_4_split_goal_5 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : ((b_2 % ( 2 ) ) <> 1)) (PreH2 : (b_2 > 0)) (PreH3 : (0 < modulus)) (PreH4 : ((modulus * 2 ) <= INT_MAX)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 <= INT_MAX)) (PreH7 : (flag = 1)) (PreH8 : ((0 - modulus ) < a_2)) (PreH9 : (a_2 < modulus)) (PreH10 : ((0 - modulus ) < res)) (PreH11 : (res < modulus)) (PreH12 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (0 <= (b_2 ÷ 2 ))
.

Definition modular_mul_return_wit_1 :=
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = (0 - 1 ))) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (ModularMul a b modulus (res * flag ) ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = (0 - 1 ))) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (ModularMul a b modulus (res * (0 - 1 ) ) ) ”
  &&  emp
).

Definition modular_mul_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = (0 - 1 ))) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (ModularMul a b modulus (res * (0 - 1 ) ) )
.

Definition modular_mul_return_wit_2 :=
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (ModularMul a b modulus (res * flag ) ) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  TT && emp 
|--
  “ (ModularMul a b modulus (res * 1 ) ) ”
  &&  emp
).

Definition modular_mul_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (modulus: Z) (b_2: Z) (flag: Z) (a_2: Z) (res: Z)  (PreH1 : (b_2 <= 0)) (PreH2 : (0 < modulus)) (PreH3 : ((modulus * 2 ) <= INT_MAX)) (PreH4 : (0 <= b_2)) (PreH5 : (b_2 <= INT_MAX)) (PreH6 : (flag = 1)) (PreH7 : ((0 - modulus ) < a_2)) (PreH8 : (a_2 < modulus)) (PreH9 : ((0 - modulus ) < res)) (PreH10 : (res < modulus)) (PreH11 : (ModularMulProgress a b modulus a_2 b_2 res flag )),
  (ModularMul a b modulus (res * 1 ) )
.

Module Type VC_Correct.


Axiom proof_of_modular_mul_safety_wit_1 : modular_mul_safety_wit_1.
Axiom proof_of_modular_mul_safety_wit_2 : modular_mul_safety_wit_2.
Axiom proof_of_modular_mul_safety_wit_3 : modular_mul_safety_wit_3.
Axiom proof_of_modular_mul_safety_wit_4 : modular_mul_safety_wit_4.
Axiom proof_of_modular_mul_safety_wit_5 : modular_mul_safety_wit_5.
Axiom proof_of_modular_mul_safety_wit_6 : modular_mul_safety_wit_6.
Axiom proof_of_modular_mul_safety_wit_7 : modular_mul_safety_wit_7.
Axiom proof_of_modular_mul_safety_wit_8 : modular_mul_safety_wit_8.
Axiom proof_of_modular_mul_safety_wit_9 : modular_mul_safety_wit_9.
Axiom proof_of_modular_mul_safety_wit_10 : modular_mul_safety_wit_10.
Axiom proof_of_modular_mul_safety_wit_11 : modular_mul_safety_wit_11.
Axiom proof_of_modular_mul_safety_wit_12 : modular_mul_safety_wit_12.
Axiom proof_of_modular_mul_safety_wit_13 : modular_mul_safety_wit_13.
Axiom proof_of_modular_mul_safety_wit_14 : modular_mul_safety_wit_14.
Axiom proof_of_modular_mul_safety_wit_15 : modular_mul_safety_wit_15.
Axiom proof_of_modular_mul_safety_wit_16 : modular_mul_safety_wit_16.
Axiom proof_of_modular_mul_safety_wit_17 : modular_mul_safety_wit_17.
Axiom proof_of_modular_mul_safety_wit_18 : modular_mul_safety_wit_18.
Axiom proof_of_modular_mul_safety_wit_19 : modular_mul_safety_wit_19.
Axiom proof_of_modular_mul_safety_wit_20 : modular_mul_safety_wit_20.
Axiom proof_of_modular_mul_safety_wit_21 : modular_mul_safety_wit_21.
Axiom proof_of_modular_mul_safety_wit_22 : modular_mul_safety_wit_22.
Axiom proof_of_modular_mul_safety_wit_23 : modular_mul_safety_wit_23.
Axiom proof_of_modular_mul_safety_wit_24 : modular_mul_safety_wit_24.
Axiom proof_of_modular_mul_safety_wit_25 : modular_mul_safety_wit_25.
Axiom proof_of_modular_mul_safety_wit_26 : modular_mul_safety_wit_26.
Axiom proof_of_modular_mul_safety_wit_27 : modular_mul_safety_wit_27.
Axiom proof_of_modular_mul_safety_wit_28 : modular_mul_safety_wit_28.
Axiom proof_of_modular_mul_safety_wit_29 : modular_mul_safety_wit_29.
Axiom proof_of_modular_mul_safety_wit_30 : modular_mul_safety_wit_30.
Axiom proof_of_modular_mul_safety_wit_31 : modular_mul_safety_wit_31.
Axiom proof_of_modular_mul_safety_wit_32 : modular_mul_safety_wit_32.
Axiom proof_of_modular_mul_safety_wit_33 : modular_mul_safety_wit_33.
Axiom proof_of_modular_mul_safety_wit_34 : modular_mul_safety_wit_34.
Axiom proof_of_modular_mul_safety_wit_35 : modular_mul_safety_wit_35.
Axiom proof_of_modular_mul_safety_wit_36 : modular_mul_safety_wit_36.
Axiom proof_of_modular_mul_entail_wit_1_1 : modular_mul_entail_wit_1_1.
Axiom proof_of_modular_mul_entail_wit_1_2 : modular_mul_entail_wit_1_2.
Axiom proof_of_modular_mul_entail_wit_2_1 : modular_mul_entail_wit_2_1.
Axiom proof_of_modular_mul_entail_wit_2_2 : modular_mul_entail_wit_2_2.
Axiom proof_of_modular_mul_entail_wit_2_3 : modular_mul_entail_wit_2_3.
Axiom proof_of_modular_mul_entail_wit_2_4 : modular_mul_entail_wit_2_4.
Axiom proof_of_modular_mul_return_wit_1 : modular_mul_return_wit_1.
Axiom proof_of_modular_mul_return_wit_2 : modular_mul_return_wit_2.

End VC_Correct.
