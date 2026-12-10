From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module gmp_clz.
Definition default : naive_C_Rules.Spec ([u32], u32)%ctype :=
  fun F =>
HoareFun ([u32], u32)%ctype
  (fun x =>
  (“ (0 < x) ”
  &&  “ (x <= UINT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (x * (Z.pow (2) (retval)) )) ”
  &&  “ ((x * (Z.pow (2) (retval)) ) < (Z.pow (2) (32))) ”
  &&  emp))
  F.
End gmp_clz.
End Specs.

Module FnPtrSpec.
Module gmp_clz.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_clz" ) ) Specs.gmp_clz.default.
End gmp_clz.
End FnPtrSpec.

(*----- Function gmp_clz -----*)

Definition gmp_clz_safety_wit_1 :=
forall (x: Z)  (PreH1 : (0 < x)) (PreH2 : (x <= UINT_MAX)),
  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gmp_clz_safety_wit_2 :=
forall (x: Z)  (PreH1 : (0 < x)) (PreH2 : (x <= UINT_MAX)),
  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # UInt  |-> 0)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition gmp_clz_safety_wit_3 :=
forall (x: Z)  (PreH1 : (0 < x)) (PreH2 : (x <= UINT_MAX)),
  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> 8)
  **  ((( &( "c" ) )) # UInt  |-> 0)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition gmp_clz_safety_wit_4 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : ((c % ( 8 ) ) = 0)) (PreH3 : (0 <= c)) (PreH4 : (c <= 24)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ ((32 - 8 ) <= 31) ”
  &&  “ (0 <= (32 - 8 )) ”
.

Definition gmp_clz_safety_wit_5 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : ((c % ( 8 ) ) = 0)) (PreH3 : (0 <= c)) (PreH4 : (c <= 24)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ ((32 - 8 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (32 - 8 )) ”
.

Definition gmp_clz_safety_wit_6 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : ((c % ( 8 ) ) = 0)) (PreH3 : (0 <= c)) (PreH4 : (c <= 24)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition gmp_clz_safety_wit_7 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : ((c % ( 8 ) ) = 0)) (PreH3 : (0 <= c)) (PreH4 : (c <= 24)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition gmp_clz_safety_wit_8 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : ((c % ( 8 ) ) = 0)) (PreH3 : (0 <= c)) (PreH4 : (c <= 24)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gmp_clz_safety_wit_9 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition gmp_clz_safety_wit_10 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> (c + 8 ))
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (LOCAL_SHIFT_BITS <= 31) ”
  &&  “ (0 <= LOCAL_SHIFT_BITS) ”
.

Definition gmp_clz_safety_wit_11 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : (0 <= c)) (PreH3 : (c <= 31)) (PreH4 : (0 < x_2)) (PreH5 : (x_2 < (Z.pow (2) (32)))) (PreH6 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ ((32 - 1 ) <= 31) ”
  &&  “ (0 <= (32 - 1 )) ”
.

Definition gmp_clz_safety_wit_12 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : (0 <= c)) (PreH3 : (c <= 31)) (PreH4 : (0 < x_2)) (PreH5 : (x_2 < (Z.pow (2) (32)))) (PreH6 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ ((32 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (32 - 1 )) ”
.

Definition gmp_clz_safety_wit_13 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : (0 <= c)) (PreH3 : (c <= 31)) (PreH4 : (0 < x_2)) (PreH5 : (x_2 < (Z.pow (2) (32)))) (PreH6 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition gmp_clz_safety_wit_14 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : (0 <= c)) (PreH3 : (c <= 31)) (PreH4 : (0 < x_2)) (PreH5 : (x_2 < (Z.pow (2) (32)))) (PreH6 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_clz_safety_wit_15 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : (0 <= c)) (PreH3 : (c <= 31)) (PreH4 : (0 < x_2)) (PreH5 : (x_2 < (Z.pow (2) (32)))) (PreH6 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gmp_clz_safety_wit_16 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> c)
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_clz_safety_wit_17 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> (c + 1 ))
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (1 <= 31) ”
  &&  “ (0 <= 1) ”
.

Definition gmp_clz_safety_wit_18 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((( &( "x" ) )) # UInt  |-> x_2)
  **  ((( &( "c" ) )) # UInt  |-> (c + 1 ))
  **  ((( &( "LOCAL_SHIFT_BITS" ) )) # Int  |-> LOCAL_SHIFT_BITS)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_clz_entail_wit_1 :=
(
forall (x: Z)  (PreH1 : (0 < x)) (PreH2 : (x <= UINT_MAX)),
  TT && emp 
|--
  “ (x = (x * (Z.pow (2) (0)) )) ”
  &&  “ ((0 % ( 8 ) ) = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 24) ”
  &&  “ (0 < x) ”
  &&  “ (x < (Z.pow (2) (32))) ”
  &&  “ (8 = 8) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (0 < x)) (PreH2 : (x <= UINT_MAX)),
  TT && emp 
|--
  “ (x < (Z.pow (2) (32))) ”
  &&  “ (x = (x * (Z.pow (2) (0)) )) ”
  &&  emp
).

Definition gmp_clz_entail_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (0 < x)) (PreH2 : (x <= UINT_MAX)),
  (x < (Z.pow (2) (32)))
.

Definition gmp_clz_entail_wit_1_split_goal_2 :=
forall (x: Z)  (PreH1 : (0 < x)) (PreH2 : (x <= UINT_MAX)),
  (x = (x * (Z.pow (2) (0)) ))
.

Definition gmp_clz_entail_wit_2 :=
(
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  TT && emp 
|--
  “ ((unsigned_last_nbits ((Z.shiftl x_2 LOCAL_SHIFT_BITS)) (32)) = (x * (Z.pow (2) ((c + 8 ))) )) ”
  &&  “ (((c + 8 ) % ( 8 ) ) = 0) ”
  &&  “ (0 <= (c + 8 )) ”
  &&  “ ((c + 8 ) <= 24) ”
  &&  “ (0 < (unsigned_last_nbits ((Z.shiftl x_2 LOCAL_SHIFT_BITS)) (32))) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl x_2 LOCAL_SHIFT_BITS)) (32)) < (Z.pow (2) (32))) ”
  &&  “ (LOCAL_SHIFT_BITS = 8) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  TT && emp 
|--
  “ ((unsigned_last_nbits ((Z.shiftl x_2 8)) (32)) < (Z.pow (2) (32))) ”
  &&  “ (0 < (unsigned_last_nbits ((Z.shiftl x_2 8)) (32))) ”
  &&  “ ((c + 8 ) <= 24) ”
  &&  “ (((c + 8 ) % ( 8 ) ) = 0) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl x_2 8)) (32)) = (x * (Z.pow (2) ((c + 8 ))) )) ”
  &&  emp
).

Definition gmp_clz_entail_wit_2_split_goal_1 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  ((unsigned_last_nbits ((Z.shiftl x_2 8)) (32)) < (Z.pow (2) (32)))
.

Definition gmp_clz_entail_wit_2_split_goal_2 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  (0 < (unsigned_last_nbits ((Z.shiftl x_2 8)) (32)))
.

Definition gmp_clz_entail_wit_2_split_goal_3 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  ((c + 8 ) <= 24)
.

Definition gmp_clz_entail_wit_2_split_goal_4 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  (((c + 8 ) % ( 8 ) ) = 0)
.

Definition gmp_clz_entail_wit_2_split_goal_5 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  ((unsigned_last_nbits ((Z.shiftl x_2 8)) (32)) = (x * (Z.pow (2) ((c + 8 ))) ))
.

Definition gmp_clz_entail_wit_3 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 255 (32 - 8 ))) <> 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : ((c % ( 8 ) ) = 0)) (PreH4 : (0 <= c)) (PreH5 : (c <= 24)) (PreH6 : (0 < x_2)) (PreH7 : (x_2 < (Z.pow (2) (32)))) (PreH8 : (LOCAL_SHIFT_BITS = 8)),
  TT && emp 
|--
  “ (x_2 = (x * (Z.pow (2) (c)) )) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 31) ”
  &&  “ (0 < x_2) ”
  &&  “ (x_2 < (Z.pow (2) (32))) ”
  &&  “ (LOCAL_SHIFT_BITS = 8) ”
  &&  emp
.

Definition gmp_clz_entail_wit_4 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH2 : (0 <= c)) (PreH3 : (c <= 31)) (PreH4 : (0 < x_2)) (PreH5 : (x_2 < (Z.pow (2) (32)))) (PreH6 : (LOCAL_SHIFT_BITS = 8)),
  TT && emp 
|--
  “ (x_2 = (x * (Z.pow (2) (c)) )) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 31) ”
  &&  “ (0 < x_2) ”
  &&  “ (x_2 < (Z.pow (2) (32))) ”
  &&  “ (LOCAL_SHIFT_BITS = 8) ”
  &&  emp
.

Definition gmp_clz_entail_wit_5 :=
(
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  TT && emp 
|--
  “ ((unsigned_last_nbits ((Z.shiftl x_2 1)) (32)) = (x * (Z.pow (2) ((c + 1 ))) )) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= 31) ”
  &&  “ (0 < (unsigned_last_nbits ((Z.shiftl x_2 1)) (32))) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl x_2 1)) (32)) < (Z.pow (2) (32))) ”
  &&  “ (LOCAL_SHIFT_BITS = 8) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  TT && emp 
|--
  “ ((unsigned_last_nbits ((Z.shiftl x_2 1)) (32)) < (Z.pow (2) (32))) ”
  &&  “ (0 < (unsigned_last_nbits ((Z.shiftl x_2 1)) (32))) ”
  &&  “ ((c + 1 ) <= 31) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl x_2 1)) (32)) = (x * (Z.pow (2) ((c + 1 ))) )) ”
  &&  emp
).

Definition gmp_clz_entail_wit_5_split_goal_1 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((unsigned_last_nbits ((Z.shiftl x_2 1)) (32)) < (Z.pow (2) (32)))
.

Definition gmp_clz_entail_wit_5_split_goal_2 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  (0 < (unsigned_last_nbits ((Z.shiftl x_2 1)) (32)))
.

Definition gmp_clz_entail_wit_5_split_goal_3 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((c + 1 ) <= 31)
.

Definition gmp_clz_entail_wit_5_split_goal_4 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) = 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((unsigned_last_nbits ((Z.shiftl x_2 1)) (32)) = (x * (Z.pow (2) ((c + 1 ))) ))
.

Definition gmp_clz_return_wit_1 :=
(
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) <> 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  TT && emp 
|--
  “ (0 <= c) ”
  &&  “ (c < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (x * (Z.pow (2) (c)) )) ”
  &&  “ ((x * (Z.pow (2) (c)) ) < (Z.pow (2) (32))) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) <> 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  TT && emp 
|--
  “ ((Z.pow (2) (31)) <= x_2) ”
  &&  emp
).

Definition gmp_clz_return_wit_1_split_goal_1 :=
forall (x: Z) (x_2: Z) (c: Z) (LOCAL_SHIFT_BITS: Z)  (PreH1 : ((Z.land x_2 (Z.shiftl 1 (32 - 1 ))) <> 0)) (PreH2 : (x_2 = (x * (Z.pow (2) (c)) ))) (PreH3 : (0 <= c)) (PreH4 : (c <= 31)) (PreH5 : (0 < x_2)) (PreH6 : (x_2 < (Z.pow (2) (32)))) (PreH7 : (LOCAL_SHIFT_BITS = 8)),
  ((Z.pow (2) (31)) <= x_2)
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_gmp_clz_safety_wit_1 : gmp_clz_safety_wit_1.
Axiom proof_of_gmp_clz_safety_wit_2 : gmp_clz_safety_wit_2.
Axiom proof_of_gmp_clz_safety_wit_3 : gmp_clz_safety_wit_3.
Axiom proof_of_gmp_clz_safety_wit_4 : gmp_clz_safety_wit_4.
Axiom proof_of_gmp_clz_safety_wit_5 : gmp_clz_safety_wit_5.
Axiom proof_of_gmp_clz_safety_wit_6 : gmp_clz_safety_wit_6.
Axiom proof_of_gmp_clz_safety_wit_7 : gmp_clz_safety_wit_7.
Axiom proof_of_gmp_clz_safety_wit_8 : gmp_clz_safety_wit_8.
Axiom proof_of_gmp_clz_safety_wit_9 : gmp_clz_safety_wit_9.
Axiom proof_of_gmp_clz_safety_wit_10 : gmp_clz_safety_wit_10.
Axiom proof_of_gmp_clz_safety_wit_11 : gmp_clz_safety_wit_11.
Axiom proof_of_gmp_clz_safety_wit_12 : gmp_clz_safety_wit_12.
Axiom proof_of_gmp_clz_safety_wit_13 : gmp_clz_safety_wit_13.
Axiom proof_of_gmp_clz_safety_wit_14 : gmp_clz_safety_wit_14.
Axiom proof_of_gmp_clz_safety_wit_15 : gmp_clz_safety_wit_15.
Axiom proof_of_gmp_clz_safety_wit_16 : gmp_clz_safety_wit_16.
Axiom proof_of_gmp_clz_safety_wit_17 : gmp_clz_safety_wit_17.
Axiom proof_of_gmp_clz_safety_wit_18 : gmp_clz_safety_wit_18.
Axiom proof_of_gmp_clz_entail_wit_1 : gmp_clz_entail_wit_1.
Axiom proof_of_gmp_clz_entail_wit_2 : gmp_clz_entail_wit_2.
Axiom proof_of_gmp_clz_entail_wit_3 : gmp_clz_entail_wit_3.
Axiom proof_of_gmp_clz_entail_wit_4 : gmp_clz_entail_wit_4.
Axiom proof_of_gmp_clz_entail_wit_5 : gmp_clz_entail_wit_5.
Axiom proof_of_gmp_clz_return_wit_1 : gmp_clz_return_wit_1.

End VC_Correct.
