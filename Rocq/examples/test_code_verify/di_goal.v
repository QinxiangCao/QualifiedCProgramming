From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.di_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

(*----- Function check_mpz_div_identity -----*)

Definition check_mpz_div_identity_safety_wit_1 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (((B * Q ) + R ) < A)) (PreH2 : (retval_2 = (-1))) (PreH3 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "reconstructed" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "r" ) )) # Ptr  |-> r_pre)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_mpz_div_identity_safety_wit_2 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (((B * Q ) + R ) = A)) (PreH2 : (retval_2 = 0)) (PreH3 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "reconstructed" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "r" ) )) # Ptr  |-> r_pre)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_mpz_div_identity_safety_wit_3 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (((B * Q ) + R ) > A)) (PreH2 : (retval_2 = 1)) (PreH3 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "reconstructed" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "r" ) )) # Ptr  |-> r_pre)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_mpz_div_identity_safety_wit_4 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (((B * Q ) + R ) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "reconstructed" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "r" ) )) # Ptr  |-> r_pre)
|--
  “ False ”
.

Definition check_mpz_div_identity_safety_wit_5 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) = A)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "reconstructed" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "r" ) )) # Ptr  |-> r_pre)
|--
  “ False ”
.

Definition check_mpz_div_identity_safety_wit_6 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (((B * Q ) + R ) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "reconstructed" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "r" ) )) # Ptr  |-> r_pre)
|--
  “ False ”
.

Definition check_mpz_div_identity_return_wit_1 :=
(
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval <> 0)),
  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
|--
  “ (0 = (Z.b2z ((Z.eqb (A) (((B * Q ) + R )))))) ”
  &&  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z r_pre R )
) \/
(
forall (R: Z) (Q: Z) (B: Z) (A: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval <> 0)),
  TT && emp 
|--
  “ (0 = (Z.b2z ((Z.eqb (A) (((B * Q ) + R )))))) ”
  &&  emp
).

Definition check_mpz_div_identity_return_wit_1_split_goal_1 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval <> 0)),
  (0 = (Z.b2z ((Z.eqb (A) (((B * Q ) + R ))))))
.

Definition check_mpz_div_identity_return_wit_2 :=
(
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (((B * Q ) + R ) = A)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval <> 0)),
  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
|--
  “ (1 = (Z.b2z ((Z.eqb (A) (((B * Q ) + R )))))) ”
  &&  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z r_pre R )
) \/
(
forall (R: Z) (Q: Z) (B: Z) (A: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (((B * Q ) + R ) = A)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval <> 0)),
  TT && emp 
|--
  “ (1 = (Z.b2z ((Z.eqb (((B * Q ) + R )) (((B * Q ) + R )))))) ”
  &&  emp
).

Definition check_mpz_div_identity_return_wit_2_split_goal_1 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (((B * Q ) + R ) = A)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval <> 0)),
  (1 = (Z.b2z ((Z.eqb (((B * Q ) + R )) (((B * Q ) + R ))))))
.

Definition check_mpz_div_identity_return_wit_3 :=
(
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval <> 0)),
  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
|--
  “ (0 = (Z.b2z ((Z.eqb (A) (((B * Q ) + R )))))) ”
  &&  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z r_pre R )
) \/
(
forall (R: Z) (Q: Z) (B: Z) (A: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval <> 0)),
  TT && emp 
|--
  “ (0 = (Z.b2z ((Z.eqb (A) (((B * Q ) + R )))))) ”
  &&  emp
).

Definition check_mpz_div_identity_return_wit_3_split_goal_1 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval <> 0)),
  (0 = (Z.b2z ((Z.eqb (A) (((B * Q ) + R ))))))
.

Definition check_mpz_div_identity_partial_solve_wit_1 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z),
  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z r_pre R )
|--
  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z r_pre R )
.

Definition check_mpz_div_identity_partial_solve_wit_2 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (PreH1 : (retval <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z r_pre R )
|--
  “ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z r_pre R )
.

Definition check_mpz_div_identity_partial_solve_wit_3 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (PreH1 : (retval <> 0)),
  (store_Z retval 0 )
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z r_pre R )
|--
  “ (retval <> 0) ”
  &&  (store_Z retval 0 )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
.

Definition check_mpz_div_identity_partial_solve_wit_4_pure :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (PreH1 : (retval <> 0)),
  (store_Z retval (B * Q ) )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "reconstructed" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "q" ) )) # Ptr  |-> q_pre)
  **  ((( &( "r" ) )) # Ptr  |-> r_pre)
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
|--
  “ (retval = retval) ”
.

Definition check_mpz_div_identity_partial_solve_wit_4_aux :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (PreH1 : (retval <> 0)),
  (store_Z retval (B * Q ) )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
|--
  “ (retval = retval) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval (B * Q ) )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z a_pre A )
.

Definition check_mpz_div_identity_partial_solve_wit_4 := check_mpz_div_identity_partial_solve_wit_4_pure -> check_mpz_div_identity_partial_solve_wit_4_aux.

Definition check_mpz_div_identity_partial_solve_wit_5 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (PreH1 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
  **  (store_Z a_pre A )
|--
  “ (retval <> 0) ”
  &&  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
.

Definition check_mpz_div_identity_partial_solve_wit_6 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
|--
  “ (retval_2 <> 0) ”
  &&  “ (((B * Q ) + R ) < A) ”
  &&  “ (retval_2 = (-1)) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
.

Definition check_mpz_div_identity_partial_solve_wit_7 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (((B * Q ) + R ) = A)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
|--
  “ (retval_2 = 0) ”
  &&  “ (((B * Q ) + R ) = A) ”
  &&  “ (retval_2 = 0) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
.

Definition check_mpz_div_identity_partial_solve_wit_8 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval <> 0)),
  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
|--
  “ (retval_2 <> 0) ”
  &&  “ (((B * Q ) + R ) > A) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval ((B * Q ) + R ) )
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
.

Definition check_mpz_div_identity_partial_solve_wit_9 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (ptr: Z) (cap: Z) (size: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) < A)) (PreH3 : (retval_2 = (-1))) (PreH4 : (retval <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
|--
  “ (retval_2 <> 0) ”
  &&  “ (((B * Q ) + R ) < A) ”
  &&  “ (retval_2 = (-1)) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
.

Definition check_mpz_div_identity_partial_solve_wit_10 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (ptr: Z) (cap: Z) (size: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (((B * Q ) + R ) = A)) (PreH3 : (retval_2 = 0)) (PreH4 : (retval <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
|--
  “ (retval_2 = 0) ”
  &&  “ (((B * Q ) + R ) = A) ”
  &&  “ (retval_2 = 0) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
.

Definition check_mpz_div_identity_partial_solve_wit_11 :=
forall (R: Z) (Q: Z) (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (q_pre: Z) (r_pre: Z) (retval: Z) (retval_2: Z) (ptr: Z) (cap: Z) (size: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (((B * Q ) + R ) > A)) (PreH3 : (retval_2 = 1)) (PreH4 : (retval <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
|--
  “ (retval_2 <> 0) ”
  &&  “ (((B * Q ) + R ) > A) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre A )
  **  (store_Z r_pre R )
  **  (store_Z b_pre B )
  **  (store_Z q_pre Q )
.

(*----- Function test_mpz_div_identity -----*)

Definition test_mpz_div_identity_safety_wit_1 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (B <> 0)),
  (optional_store_Z 0 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> retval_2)
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_mpz_div_identity_safety_wit_2 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (B <> 0)),
  (optional_store_Z 0 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> retval_2)
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition test_mpz_div_identity_return_wit_1 :=
(
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
|--
  “ (retval = 1) ”
  &&  “ (A = ((B * (A ÷ B ) ) + (A % ( B ) ) )) ”
  &&  (store_Z a_pre A )
  **  (store_Z b_pre B )
) \/
(
forall (B: Z) (A: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (optional_store_Z 0 rv )
|--
  “ (((qv_2 * B ) + 0 ) = ((B * (((qv_2 * B ) + 0 ) ÷ B ) ) + (((qv_2 * B ) + 0 ) % ( B ) ) )) ”
  &&  “ (retval = 1) ”
  &&  emp
).

Definition test_mpz_div_identity_return_wit_1_split_goal_1 :=
forall (B: Z) (A: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (optional_store_Z 0 rv )
|--
  “ (((qv_2 * B ) + 0 ) = ((B * (((qv_2 * B ) + 0 ) ÷ B ) ) + (((qv_2 * B ) + 0 ) % ( B ) ) )) ”
.

Definition test_mpz_div_identity_return_wit_1_split_goal_2 :=
forall (B: Z) (A: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (optional_store_Z 0 rv )
|--
  “ (retval = 1) ”
.

Definition test_mpz_div_identity_return_wit_1_split_goal_spatial :=
forall (B: Z) (A: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (optional_store_Z 0 rv )
|--
  TT && emp 
.

Definition test_mpz_div_identity_return_wit_2 :=
(
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
|--
  “ (retval = 1) ”
  &&  “ (A = ((B * (A ÷ B ) ) + (A % ( B ) ) )) ”
  &&  (store_Z a_pre A )
  **  (store_Z b_pre B )
) \/
(
forall (B: Z) (A: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (optional_store_Z 0 rv )
|--
  “ (((qv_2 * B ) + rv_2 ) = ((B * (((qv_2 * B ) + rv_2 ) ÷ B ) ) + (((qv_2 * B ) + rv_2 ) % ( B ) ) )) ”
  &&  “ (retval = 1) ”
  &&  emp
).

Definition test_mpz_div_identity_return_wit_2_split_goal_1 :=
forall (B: Z) (A: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (optional_store_Z 0 rv )
|--
  “ (((qv_2 * B ) + rv_2 ) = ((B * (((qv_2 * B ) + rv_2 ) ÷ B ) ) + (((qv_2 * B ) + rv_2 ) % ( B ) ) )) ”
.

Definition test_mpz_div_identity_return_wit_2_split_goal_2 :=
forall (B: Z) (A: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (optional_store_Z 0 rv )
|--
  “ (retval = 1) ”
.

Definition test_mpz_div_identity_return_wit_2_split_goal_spatial :=
forall (B: Z) (A: Z) (retval_2: Z) (retval_3: Z) (qv: Z) (rv: Z) (retval_4: Z) (rv_2: Z) (qv_2: Z) (retval: Z) (PreH1 : (retval = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_4)) (PreH8 : (retval_4 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_4 rv )) (PreH10 : (retval_3 <> 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (B <> 0)),
  (optional_store_Z 0 rv )
|--
  TT && emp 
.

Definition test_mpz_div_identity_partial_solve_wit_1 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (PreH1 : (B <> 0)),
  (store_Z a_pre A )
  **  (store_Z b_pre B )
|--
  “ (B <> 0) ”
  &&  (store_Z a_pre A )
  **  (store_Z b_pre B )
.

Definition test_mpz_div_identity_partial_solve_wit_2 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (B <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
|--
  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
.

Definition test_mpz_div_identity_partial_solve_wit_3 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (B <> 0)),
  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
.

Definition test_mpz_div_identity_partial_solve_wit_4 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (B <> 0)),
  (store_Z retval 0 )
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
.

Definition test_mpz_div_identity_partial_solve_wit_5 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (B <> 0)),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
.

Definition test_mpz_div_identity_partial_solve_wit_6_pure :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (B <> 0)),
  (optional_store_Z 0 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> retval_2)
  **  ((( &( "q" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
|--
  “ (retval = retval) ”
  &&  “ (0 = 0) ”
  &&  “ (a_pre = a_pre) ”
  &&  “ (b_pre = b_pre) ”
  &&  “ (2 = 2) ”
  &&  “ (B <> 0) ”
  &&  “ (2 = 2) ”
.

Definition test_mpz_div_identity_partial_solve_wit_6_aux :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (B <> 0)),
  (optional_store_Z 0 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z a_pre A )
  **  (store_Z b_pre B )
|--
  “ (retval = retval) ”
  &&  “ (0 = 0) ”
  &&  “ (a_pre = a_pre) ”
  &&  “ (b_pre = b_pre) ”
  &&  “ (2 = 2) ”
  &&  “ (B <> 0) ”
  &&  “ (2 = 2) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (optional_store_Z retval 0 )
  **  (optional_store_Z 0 0 )
  **  (store_Z retval_2 0 )
.

Definition test_mpz_div_identity_partial_solve_wit_6 := test_mpz_div_identity_partial_solve_wit_6_pure -> test_mpz_div_identity_partial_solve_wit_6_aux.

Definition test_mpz_div_identity_partial_solve_wit_7 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (PreH1 : (mpz_div_qr_math 2 A B qv rv )) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : (B <> 0)),
  (store_Z a_pre A )
  **  (store_Z b_pre B )
  **  (optional_store_Z retval qv )
  **  (optional_store_Z 0 rv )
  **  (store_Z retval_2 0 )
|--
  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z a_pre A )
  **  (store_Z retval qv )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_8_pure :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval_2: Z) (retval: Z) (qv: Z) (rv: Z) (retval_3: Z) (PreH1 : (mpz_div_qr_math 2 A B qv rv )) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH5 : (retval <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (B <> 0)),
  (store_Z retval A )
  **  (store_Z a_pre A )
  **  (store_Z retval_2 qv )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> retval)
  **  ((( &( "q" ) )) # Ptr  |-> retval_2)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (retval = retval) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
.

Definition test_mpz_div_identity_partial_solve_wit_8_aux :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval_2: Z) (retval: Z) (qv: Z) (rv: Z) (retval_3: Z) (PreH1 : (mpz_div_qr_math 2 A B qv rv )) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH5 : (retval <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (B <> 0)),
  (store_Z retval A )
  **  (store_Z a_pre A )
  **  (store_Z retval_2 qv )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
|--
  “ (retval = retval) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z retval A )
  **  (store_Z b_pre B )
  **  (store_Z a_pre A )
  **  (store_Z retval_2 qv )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_8 := test_mpz_div_identity_partial_solve_wit_8_pure -> test_mpz_div_identity_partial_solve_wit_8_aux.

Definition test_mpz_div_identity_partial_solve_wit_9 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (PreH1 : (retval_2 = retval_2)) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  (store_Z retval_2 rv_2 )
  **  (store_Z b_pre B )
  **  (store_Z a_pre A )
  **  (store_Z retval qv )
  **  (optional_store_Z 0 rv )
|--
  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (rv_2 = 0) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (store_Z retval qv )
  **  (store_Z retval_2 0 )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_10 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (PreH1 : (retval_2 = retval_2)) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  (store_Z retval_2 rv_2 )
  **  (store_Z b_pre B )
  **  (store_Z a_pre A )
  **  (store_Z retval qv )
  **  (optional_store_Z 0 rv )
|--
  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (same_sign rv_2 A ) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (store_Z retval qv )
  **  (store_Z retval_2 rv_2 )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_11 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (retval_4: Z) (PreH1 : (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (store_Z retval qv )
  **  (store_Z retval_2 0 )
  **  (optional_store_Z 0 rv )
|--
  “ (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 )))))) ”
  &&  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (rv_2 = 0) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (store_Z retval qv )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_12 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (retval_4: Z) (PreH1 : (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (store_Z retval qv )
  **  (store_Z retval_2 rv_2 )
  **  (optional_store_Z 0 rv )
|--
  “ (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 )))))) ”
  &&  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (same_sign rv_2 A ) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z retval_2 rv_2 )
  **  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (store_Z retval qv )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_13 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (retval_4: Z) (ptr: Z) (cap: Z) (size: Z) (PreH1 : (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (store_Z retval qv )
  **  (optional_store_Z 0 rv )
|--
  “ (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 )))))) ”
  &&  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (rv_2 = 0) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z retval qv )
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_14 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (retval_4: Z) (ptr: Z) (cap: Z) (size: Z) (PreH1 : (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (store_Z retval qv )
  **  (optional_store_Z 0 rv )
|--
  “ (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 )))))) ”
  &&  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (same_sign rv_2 A ) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  (store_Z retval qv )
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_15 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (retval_4: Z) (ptr: Z) (cap: Z) (size: Z) (ptr_2: Z) (cap_2: Z) (size_2: Z) (PreH1 : (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
|--
  “ (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 )))))) ”
  &&  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (rv_2 = 0) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_16 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (retval_4: Z) (ptr: Z) (cap: Z) (size: Z) (ptr_2: Z) (cap_2: Z) (size_2: Z) (PreH1 : (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
|--
  “ (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 )))))) ”
  &&  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (same_sign rv_2 A ) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_17 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (retval_4: Z) (ptr: Z) (cap: Z) (size: Z) (PreH1 : (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (rv_2 = 0)) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
|--
  “ (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + 0 )) (((B * qv ) + 0 )))))) ”
  &&  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (rv_2 = 0) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + 0 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_partial_solve_wit_18 :=
forall (B: Z) (A: Z) (a_pre: Z) (b_pre: Z) (retval: Z) (retval_2: Z) (qv: Z) (rv: Z) (retval_3: Z) (rv_2: Z) (qv_2: Z) (retval_4: Z) (ptr: Z) (cap: Z) (size: Z) (PreH1 : (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 ))))))) (PreH2 : (B <> 0)) (PreH3 : (A = ((qv_2 * B ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs (B)))) (PreH5 : (same_sign rv_2 A )) (PreH6 : (mpz_div_qr_math 2 A B qv rv )) (PreH7 : (0 <= retval_3)) (PreH8 : (retval_3 <= 1)) (PreH9 : (mpz_div_qr_ret_ok retval_3 rv )) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : (B <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
|--
  “ (retval_4 = (Z.b2z ((Z.eqb (((qv_2 * B ) + rv_2 )) (((B * qv ) + rv_2 )))))) ”
  &&  “ (B <> 0) ”
  &&  “ (A = ((qv_2 * B ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (B))) ”
  &&  “ (same_sign rv_2 A ) ”
  &&  “ (mpz_div_qr_math 2 A B qv rv ) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval_3 rv ) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (B <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a_pre ((qv_2 * B ) + rv_2 ) )
  **  (store_Z b_pre B )
  **  (optional_store_Z 0 rv )
.

Definition test_mpz_div_identity_which_implies_wit_1 :=
(
  TT && emp 
|--
  (optional_store_Z 0 0 )
) \/
(
  TT && emp 
|--
  (optional_store_Z 0 0 )
).

Definition test_mpz_div_identity_which_implies_wit_1_split_goal_spatial :=
  TT && emp 
|--
  (optional_store_Z 0 0 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_check_mpz_div_identity_safety_wit_1 : check_mpz_div_identity_safety_wit_1.
Axiom proof_of_check_mpz_div_identity_safety_wit_2 : check_mpz_div_identity_safety_wit_2.
Axiom proof_of_check_mpz_div_identity_safety_wit_3 : check_mpz_div_identity_safety_wit_3.
Axiom proof_of_check_mpz_div_identity_safety_wit_4 : check_mpz_div_identity_safety_wit_4.
Axiom proof_of_check_mpz_div_identity_safety_wit_5 : check_mpz_div_identity_safety_wit_5.
Axiom proof_of_check_mpz_div_identity_safety_wit_6 : check_mpz_div_identity_safety_wit_6.
Axiom proof_of_check_mpz_div_identity_return_wit_1 : check_mpz_div_identity_return_wit_1.
Axiom proof_of_check_mpz_div_identity_return_wit_2 : check_mpz_div_identity_return_wit_2.
Axiom proof_of_check_mpz_div_identity_return_wit_3 : check_mpz_div_identity_return_wit_3.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_1 : check_mpz_div_identity_partial_solve_wit_1.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_2 : check_mpz_div_identity_partial_solve_wit_2.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_3 : check_mpz_div_identity_partial_solve_wit_3.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_4_pure : check_mpz_div_identity_partial_solve_wit_4_pure.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_4 : check_mpz_div_identity_partial_solve_wit_4.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_5 : check_mpz_div_identity_partial_solve_wit_5.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_6 : check_mpz_div_identity_partial_solve_wit_6.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_7 : check_mpz_div_identity_partial_solve_wit_7.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_8 : check_mpz_div_identity_partial_solve_wit_8.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_9 : check_mpz_div_identity_partial_solve_wit_9.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_10 : check_mpz_div_identity_partial_solve_wit_10.
Axiom proof_of_check_mpz_div_identity_partial_solve_wit_11 : check_mpz_div_identity_partial_solve_wit_11.
Axiom proof_of_test_mpz_div_identity_safety_wit_1 : test_mpz_div_identity_safety_wit_1.
Axiom proof_of_test_mpz_div_identity_safety_wit_2 : test_mpz_div_identity_safety_wit_2.
Axiom proof_of_test_mpz_div_identity_return_wit_1 : test_mpz_div_identity_return_wit_1.
Axiom proof_of_test_mpz_div_identity_return_wit_2 : test_mpz_div_identity_return_wit_2.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_1 : test_mpz_div_identity_partial_solve_wit_1.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_2 : test_mpz_div_identity_partial_solve_wit_2.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_3 : test_mpz_div_identity_partial_solve_wit_3.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_4 : test_mpz_div_identity_partial_solve_wit_4.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_5 : test_mpz_div_identity_partial_solve_wit_5.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_6_pure : test_mpz_div_identity_partial_solve_wit_6_pure.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_6 : test_mpz_div_identity_partial_solve_wit_6.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_7 : test_mpz_div_identity_partial_solve_wit_7.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_8_pure : test_mpz_div_identity_partial_solve_wit_8_pure.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_8 : test_mpz_div_identity_partial_solve_wit_8.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_9 : test_mpz_div_identity_partial_solve_wit_9.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_10 : test_mpz_div_identity_partial_solve_wit_10.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_11 : test_mpz_div_identity_partial_solve_wit_11.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_12 : test_mpz_div_identity_partial_solve_wit_12.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_13 : test_mpz_div_identity_partial_solve_wit_13.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_14 : test_mpz_div_identity_partial_solve_wit_14.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_15 : test_mpz_div_identity_partial_solve_wit_15.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_16 : test_mpz_div_identity_partial_solve_wit_16.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_17 : test_mpz_div_identity_partial_solve_wit_17.
Axiom proof_of_test_mpz_div_identity_partial_solve_wit_18 : test_mpz_div_identity_partial_solve_wit_18.
Axiom proof_of_test_mpz_div_identity_which_implies_wit_1 : test_mpz_div_identity_which_implies_wit_1.

End VC_Correct.
