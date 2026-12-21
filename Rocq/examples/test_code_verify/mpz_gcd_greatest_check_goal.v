From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import mpz_gcd_greatest_check_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.test_code_verify Require Import mpz_gcd_greatest_check_c_program_spec.
Import mpz_gcd_greatest_check_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.mpz_gcd_greatest_check_lib.
Local Open Scope sac_scope.

(*----- Function mpz_gcd_greatest_check -----*)

Definition mpz_gcd_greatest_check_safety_wit_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z) (retval: Z)  (PreH1 : (D > (Zgcd (A) (B)))) (PreH2 : (retval = 1)) (PreH3 : (D <= (Zgcd (A) (B)))),
  (store_Z d D )
  **  (store_Z g (Zgcd (A) (B)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "comparison" ) )) # Int  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ False ”
.

Definition mpz_gcd_greatest_check_safety_wit_2 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z) (retval: Z)  (PreH1 : (D < (Zgcd (A) (B)))) (PreH2 : (retval = (-1))) (PreH3 : (D <= (Zgcd (A) (B)))),
  (store_Z d D )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "comparison" ) )) # Int  |-> retval)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_greatest_check_safety_wit_3 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z) (retval: Z)  (PreH1 : (D = (Zgcd (A) (B)))) (PreH2 : (retval = 0)) (PreH3 : (D <= (Zgcd (A) (B)))),
  (store_Z d D )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "comparison" ) )) # Int  |-> retval)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_greatest_check_safety_wit_4 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (D < (Zgcd (A) (B)))) (PreH3 : (retval = (-1))) (PreH4 : (D <= (Zgcd (A) (B)))),
  (store_Z d D )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "comparison" ) )) # Int  |-> retval)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ False ”
.

Definition mpz_gcd_greatest_check_safety_wit_5 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (D = (Zgcd (A) (B)))) (PreH3 : (retval = 0)) (PreH4 : (D <= (Zgcd (A) (B)))),
  (store_Z d D )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "comparison" ) )) # Int  |-> retval)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ False ”
.

Definition mpz_gcd_greatest_check_entail_wit_1_1 :=
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (B <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (D <= (Zgcd (A) (B))) ”
  &&  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
) \/
(
forall (A: Z) (B: Z) (D: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (B <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  TT && emp 
|--
  “ (D <= (Zgcd (A) (B))) ”
  &&  emp
).

Definition mpz_gcd_greatest_check_entail_wit_1_1_split_goal_1 :=
forall (A: Z) (B: Z) (D: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (B <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  (D <= (Zgcd (A) (B)))
.

Definition mpz_gcd_greatest_check_entail_wit_1_2 :=
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (A <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (D <= (Zgcd (A) (B))) ”
  &&  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
) \/
(
forall (A: Z) (B: Z) (D: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (A <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  TT && emp 
|--
  “ (D <= (Zgcd (A) (B))) ”
  &&  emp
).

Definition mpz_gcd_greatest_check_entail_wit_1_2_split_goal_1 :=
forall (A: Z) (B: Z) (D: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (A <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  (D <= (Zgcd (A) (B)))
.

Definition mpz_gcd_greatest_check_return_wit_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (D < (Zgcd (A) (B)))) (PreH3 : (retval = (-1))) (PreH4 : (D <= (Zgcd (A) (B)))),
  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (1 = 1) ”
  &&  “ (D <= (Zgcd (A) (B))) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_gcd_greatest_check_return_wit_2 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (D = (Zgcd (A) (B)))) (PreH3 : (retval = 0)) (PreH4 : (D <= (Zgcd (A) (B)))),
  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (1 = 1) ”
  &&  “ (D <= (Zgcd (A) (B))) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z)  (PreH1 : (B <> 0)) (PreH2 : (Z.divide D A )) (PreH3 : (Z.divide D B )),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (B <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_2 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z)  (PreH1 : (A <> 0)) (PreH2 : (Z.divide D A )) (PreH3 : (Z.divide D B )),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (A <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_3 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (B <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_4 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (A <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (retval <> 0) ”
  &&  “ (A <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_5 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (B <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  (store_Z retval 0 )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  (store_Z retval 0 )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_6 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (A <> 0)) (PreH3 : (Z.divide D A )) (PreH4 : (Z.divide D B )),
  (store_Z retval 0 )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (retval <> 0) ”
  &&  “ (A <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  (store_Z retval 0 )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_7 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z)  (PreH1 : (D <= (Zgcd (A) (B)))),
  (store_Z g (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (D <= (Zgcd (A) (B))) ”
  &&  (store_Z d D )
  **  (store_Z g (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_8 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z) (retval: Z)  (PreH1 : (D < (Zgcd (A) (B)))) (PreH2 : (retval = (-1))) (PreH3 : (D <= (Zgcd (A) (B)))),
  (store_Z d D )
  **  (store_Z g (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (D < (Zgcd (A) (B))) ”
  &&  “ (retval = (-1)) ”
  &&  “ (D <= (Zgcd (A) (B))) ”
  &&  (store_Z g (Zgcd (A) (B)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_9 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z) (retval: Z)  (PreH1 : (D = (Zgcd (A) (B)))) (PreH2 : (retval = 0)) (PreH3 : (D <= (Zgcd (A) (B)))),
  (store_Z d D )
  **  (store_Z g (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (D = (Zgcd (A) (B))) ”
  &&  “ (retval = 0) ”
  &&  “ (D <= (Zgcd (A) (B))) ”
  &&  (store_Z g (Zgcd (A) (B)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_10 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z) (retval: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (D < (Zgcd (A) (B)))) (PreH2 : (retval = (-1))) (PreH3 : (D <= (Zgcd (A) (B)))),
  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (D < (Zgcd (A) (B))) ”
  &&  “ (retval = (-1)) ”
  &&  “ (D <= (Zgcd (A) (B))) ”
  &&  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_greatest_check_partial_solve_wit_11 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (g: Z) (retval: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (D = (Zgcd (A) (B)))) (PreH2 : (retval = 0)) (PreH3 : (D <= (Zgcd (A) (B)))),
  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (D = (Zgcd (A) (B))) ”
  &&  “ (retval = 0) ”
  &&  “ (D <= (Zgcd (A) (B))) ”
  &&  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_gcd_greatest_check_safety_wit_1 : mpz_gcd_greatest_check_safety_wit_1.
Axiom proof_of_mpz_gcd_greatest_check_safety_wit_2 : mpz_gcd_greatest_check_safety_wit_2.
Axiom proof_of_mpz_gcd_greatest_check_safety_wit_3 : mpz_gcd_greatest_check_safety_wit_3.
Axiom proof_of_mpz_gcd_greatest_check_safety_wit_4 : mpz_gcd_greatest_check_safety_wit_4.
Axiom proof_of_mpz_gcd_greatest_check_safety_wit_5 : mpz_gcd_greatest_check_safety_wit_5.
Axiom proof_of_mpz_gcd_greatest_check_entail_wit_1_1 : mpz_gcd_greatest_check_entail_wit_1_1.
Axiom proof_of_mpz_gcd_greatest_check_entail_wit_1_2 : mpz_gcd_greatest_check_entail_wit_1_2.
Axiom proof_of_mpz_gcd_greatest_check_return_wit_1 : mpz_gcd_greatest_check_return_wit_1.
Axiom proof_of_mpz_gcd_greatest_check_return_wit_2 : mpz_gcd_greatest_check_return_wit_2.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_1 : mpz_gcd_greatest_check_partial_solve_wit_1.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_2 : mpz_gcd_greatest_check_partial_solve_wit_2.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_3 : mpz_gcd_greatest_check_partial_solve_wit_3.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_4 : mpz_gcd_greatest_check_partial_solve_wit_4.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_5 : mpz_gcd_greatest_check_partial_solve_wit_5.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_6 : mpz_gcd_greatest_check_partial_solve_wit_6.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_7 : mpz_gcd_greatest_check_partial_solve_wit_7.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_8 : mpz_gcd_greatest_check_partial_solve_wit_8.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_9 : mpz_gcd_greatest_check_partial_solve_wit_9.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_10 : mpz_gcd_greatest_check_partial_solve_wit_10.
Axiom proof_of_mpz_gcd_greatest_check_partial_solve_wit_11 : mpz_gcd_greatest_check_partial_solve_wit_11.

End VC_Correct.
