From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_neg_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_neg_c_program_spec.
Import mpz_neg_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_neg -----*)

Definition mpz_neg_safety_wit_1_eq :=
(
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (rop = op)) (PreH2 : (same_sign z size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (size <> (INT_MIN)) ”
) \/
(
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (rop = op)) (PreH2 : (same_sign z size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (size <> (INT_MIN)) ”
).

Definition mpz_neg_safety_wit_1_eq_split_goal_1 :=
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (rop = op)) (PreH2 : (same_sign z size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (size <> (INT_MIN)) ”
.

Definition mpz_neg_safety_wit_2_neq :=
(
forall (z: Z) (rop: Z) (op: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
|--
  “ (rsize <> (INT_MIN)) ”
) \/
(
forall (z: Z) (rop: Z) (op: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
|--
  “ (rsize <> (INT_MIN)) ”
).

Definition mpz_neg_safety_wit_2_neq_split_goal_1 :=
forall (z: Z) (rop: Z) (op: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
|--
  “ (rsize <> (INT_MIN)) ”
.

Definition mpz_neg_entail_wit_1_eq :=
(
forall (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)) (PreH2 : (rop = op)),
  (store_Z op z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (rop = op) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
) \/
(
forall (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)) (PreH2 : (rop = op)),
  (store_Z op z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (rop = op) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
).

Definition mpz_neg_entail_wit_2_neq :=
forall (z: Z) (rop: Z) (op: Z) ,
  (store_Z rop z )
  **  (store_Z op z )
|--
  EX (rptr: Z)  (rsize: Z)  (rcap: Z)  (optr: Z)  (osize: Z)  (ocap: Z) ,
  “ (same_sign z rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign z osize ) ”
  &&  “ ((Zabs (osize)) <= ocap) ”
  &&  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
.

Definition mpz_neg_return_wit_1_eq :=
(
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (rop = op)) (PreH2 : (same_sign z size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-size))
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (rop = op) ”
  &&  (store_Z op (-z) )
) \/
(
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : ((-size) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : ((-size) >= INT_MIN)) (PreH5 : (rop = op)) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-size))
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  (store_Z op (-z) )
).

Definition mpz_neg_return_wit_1_eq_split_goal_spatial :=
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : ((-size) <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : ((-size) >= INT_MIN)) (PreH5 : (rop = op)) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-size))
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  (store_Z op (-z) )
.

Definition mpz_neg_return_wit_2_neq :=
(
forall (z: Z) (rop: Z) (op: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-rsize))
  **  ((&(((RE_const (rop) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&(((RE_const (op) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
|--
  (store_Z rop (-z) )
  **  (store_Z op z )
) \/
(
forall (z: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
|--
  “ ((Zabs ((-rsize))) <= rcap) ”
  &&  “ (same_sign (-z) (-rsize) ) ”
  &&  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg rptr (Zabs ((-rsize))) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs ((-z))) (Zabs ((-rsize))) )
).

Definition mpz_neg_return_wit_2_neq_split_goal_1 :=
forall (z: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
|--
  “ ((Zabs ((-rsize))) <= rcap) ”
.

Definition mpz_neg_return_wit_2_neq_split_goal_2 :=
forall (z: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
|--
  “ (same_sign (-z) (-rsize) ) ”
.

Definition mpz_neg_return_wit_2_neq_split_goal_spatial :=
forall (z: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
|--
  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg rptr (Zabs ((-rsize))) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs ((-z))) (Zabs ((-rsize))) )
.

Definition mpz_neg_partial_solve_wit_1_eq :=
forall (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)),
  (store_Z op z )
|--
  “ (rop = op) ”
  &&  “ (rop = op) ”
  &&  (store_Z op z )
.

Definition mpz_neg_partial_solve_wit_2_neq :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) ,
  (store_Z rop old )
  **  (store_Z op z )
|--
  (store_Z rop old )
  **  (store_Z op z )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_neg_safety_wit_1_eq : mpz_neg_safety_wit_1_eq.
Axiom proof_of_mpz_neg_safety_wit_2_neq : mpz_neg_safety_wit_2_neq.
Axiom proof_of_mpz_neg_entail_wit_1_eq : mpz_neg_entail_wit_1_eq.
Axiom proof_of_mpz_neg_entail_wit_2_neq : mpz_neg_entail_wit_2_neq.
Axiom proof_of_mpz_neg_return_wit_1_eq : mpz_neg_return_wit_1_eq.
Axiom proof_of_mpz_neg_return_wit_2_neq : mpz_neg_return_wit_2_neq.
Axiom proof_of_mpz_neg_partial_solve_wit_1_eq : mpz_neg_partial_solve_wit_1_eq.
Axiom proof_of_mpz_neg_partial_solve_wit_2_neq : mpz_neg_partial_solve_wit_2_neq.

End VC_Correct.
