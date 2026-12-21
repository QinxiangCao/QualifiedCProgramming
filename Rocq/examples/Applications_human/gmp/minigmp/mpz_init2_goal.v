From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_init2_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_init2_c_program_spec.
Import mpz_init2_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_init2 -----*)

Definition mpz_init2_safety_wit_1 :=
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : (bits = (alloc * 32 ))) (PreH2 : (alloc > 0)) (PreH3 : (alloc <= INT_MAX)),
  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_init2_safety_wit_2 :=
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : (bits = 0)) (PreH2 : (bits = (alloc * 32 ))) (PreH3 : (alloc > 0)) (PreH4 : (alloc <= INT_MAX)),
  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "bits" ) )) # UInt64  |-> bits)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ False ”
.

Definition mpz_init2_safety_wit_3 :=
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : (bits <> 0)) (PreH2 : (bits = (alloc * 32 ))) (PreH3 : (alloc > 0)) (PreH4 : (alloc <= INT_MAX)),
  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "bits" ) )) # UInt64  |-> (bits - 1 ))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ (32 <> 0) ”
.

Definition mpz_init2_safety_wit_4 :=
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : (bits <> 0)) (PreH2 : (bits = (alloc * 32 ))) (PreH3 : (alloc > 0)) (PreH4 : (alloc <= INT_MAX)),
  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "bits" ) )) # UInt64  |-> (bits - 1 ))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_init2_safety_wit_5 :=
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : (bits <> 0)) (PreH2 : (bits = (alloc * 32 ))) (PreH3 : (alloc > 0)) (PreH4 : (alloc <= INT_MAX)),
  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "bits" ) )) # UInt64  |-> (bits - 1 ))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpz_init2_safety_wit_6 :=
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : (bits <> 0)) (PreH2 : (bits = (alloc * 32 ))) (PreH3 : (alloc > 0)) (PreH4 : (alloc <= INT_MAX)),
  ((( &( "rn" ) )) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "bits" ) )) # UInt64  |-> (bits - 1 ))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_init2_return_wit_1 :=
(
forall (alloc: Z) (x: Z) (bits: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (bits <> 0)) (PreH3 : (bits = (alloc * 32 ))) (PreH4 : (alloc > 0)) (PreH5 : (alloc <= INT_MAX)),
  (UIntArray.undef_full retval (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)) )
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
|--
  EX (ptr: Z)  (x__mp_size: Z) ,
  “ (ptr <> 0) ”
  &&  “ (x__mp_size = 0) ”
  &&  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> alloc)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> x__mp_size)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.undef_full ptr alloc )
) \/
(
forall (alloc: Z) (bits: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (bits <> 0)) (PreH3 : (bits = (alloc * 32 ))) (PreH4 : (alloc > 0)) (PreH5 : (alloc <= INT_MAX)),
  (UIntArray.undef_full retval (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)) )
|--
  “ ((signed_last_nbits ((1 + (((alloc * 32 ) - 1 ) ÷ 32 ) )) (32)) = alloc) ”
  &&  (UIntArray.undef_full retval alloc )
).

Definition mpz_init2_return_wit_1_split_goal_1 :=
forall (alloc: Z) (bits: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (bits <> 0)) (PreH3 : (bits = (alloc * 32 ))) (PreH4 : (alloc > 0)) (PreH5 : (alloc <= INT_MAX)),
  (UIntArray.undef_full retval (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)) )
|--
  “ ((signed_last_nbits ((1 + (((alloc * 32 ) - 1 ) ÷ 32 ) )) (32)) = alloc) ”
.

Definition mpz_init2_return_wit_1_split_goal_spatial :=
forall (alloc: Z) (bits: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (bits <> 0)) (PreH3 : (bits = (alloc * 32 ))) (PreH4 : (alloc > 0)) (PreH5 : (alloc <= INT_MAX)),
  (UIntArray.undef_full retval (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)) )
|--
  (UIntArray.undef_full retval alloc )
.

Definition mpz_init2_partial_solve_wit_1_pure :=
(
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : (bits <> 0)) (PreH2 : (bits = (alloc * 32 ))) (PreH3 : (alloc > 0)) (PreH4 : (alloc <= INT_MAX)),
  ((( &( "rn" ) )) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "bits" ) )) # UInt64  |-> (bits - 1 ))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ ((signed_last_nbits ((1 + (((alloc * 32 ) - 1 ) ÷ 32 ) )) (32)) > 0) ”
) \/
(
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : ((bits - 1 ) <= UINT64_MAX)) (PreH2 : ((bits - 1 ) >= 0)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)) <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : ((signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)) >= INT_MIN)) (PreH7 : (bits <> 0)) (PreH8 : (bits = (alloc * 32 ))) (PreH9 : (alloc > 0)) (PreH10 : (alloc <= INT_MAX)),
  ((( &( "rn" ) )) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "bits" ) )) # UInt64  |-> (bits - 1 ))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ ((signed_last_nbits ((1 + (((alloc * 32 ) - 1 ) ÷ 32 ) )) (32)) > 0) ”
).

Definition mpz_init2_partial_solve_wit_1_pure_split_goal_1 :=
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : ((bits - 1 ) <= UINT64_MAX)) (PreH2 : ((bits - 1 ) >= 0)) (PreH3 : (0 <= INT_MAX)) (PreH4 : ((signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)) <= INT_MAX)) (PreH5 : (0 >= INT_MIN)) (PreH6 : ((signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)) >= INT_MIN)) (PreH7 : (bits <> 0)) (PreH8 : (bits = (alloc * 32 ))) (PreH9 : (alloc > 0)) (PreH10 : (alloc <= INT_MAX)),
  ((( &( "rn" ) )) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "bits" ) )) # UInt64  |-> (bits - 1 ))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ ((signed_last_nbits ((1 + (((alloc * 32 ) - 1 ) ÷ 32 ) )) (32)) > 0) ”
.

Definition mpz_init2_partial_solve_wit_1_aux :=
forall (alloc: Z) (x: Z) (bits: Z)  (PreH1 : (bits <> 0)) (PreH2 : (bits = (alloc * 32 ))) (PreH3 : (alloc > 0)) (PreH4 : (alloc <= INT_MAX)),
  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ ((signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)) > 0) ”
  &&  “ (bits <> 0) ”
  &&  “ (bits = (alloc * 32 )) ”
  &&  “ (alloc > 0) ”
  &&  “ (alloc <= INT_MAX) ”
  &&  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (signed_last_nbits ((1 + ((bits - 1 ) ÷ 32 ) )) (32)))
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
.

Definition mpz_init2_partial_solve_wit_1 := mpz_init2_partial_solve_wit_1_pure -> mpz_init2_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_init2_safety_wit_1 : mpz_init2_safety_wit_1.
Axiom proof_of_mpz_init2_safety_wit_2 : mpz_init2_safety_wit_2.
Axiom proof_of_mpz_init2_safety_wit_3 : mpz_init2_safety_wit_3.
Axiom proof_of_mpz_init2_safety_wit_4 : mpz_init2_safety_wit_4.
Axiom proof_of_mpz_init2_safety_wit_5 : mpz_init2_safety_wit_5.
Axiom proof_of_mpz_init2_safety_wit_6 : mpz_init2_safety_wit_6.
Axiom proof_of_mpz_init2_return_wit_1 : mpz_init2_return_wit_1.
Axiom proof_of_mpz_init2_partial_solve_wit_1_pure : mpz_init2_partial_solve_wit_1_pure.
Axiom proof_of_mpz_init2_partial_solve_wit_1 : mpz_init2_partial_solve_wit_1.

End VC_Correct.
