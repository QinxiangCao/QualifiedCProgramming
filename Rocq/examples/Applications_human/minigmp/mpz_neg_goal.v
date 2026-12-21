From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.minigmp Require Import mpz_neg_c_program.
From SimpleC.EE.Applications_human.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.minigmp Require Import mpz_neg_c_program_spec.
Import mpz_neg_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minigmp.GmpAux SimpleC.EE.Applications_human.minigmp.GmpNumber.
Import Aux.
Require Import SimpleC.EE.Applications_human.minigmp.mpz_neg_lib.
Local Open Scope sac_scope.

(*----- Function mpz_neg -----*)

Definition mpz_neg_safety_wit_1 :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
  **  ((( &( "digits" ) )) # Ptr  |-> retval_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (size <> (INT_MIN)) ”
) \/
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
  **  ((( &( "digits" ) )) # Ptr  |-> retval_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (size <> (INT_MIN)) ”
).

Definition mpz_neg_safety_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
  **  ((( &( "digits" ) )) # Ptr  |-> retval_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (size <> (INT_MIN)) ”
.

Definition mpz_neg_return_wit_1 :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-size))
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  (store_Z u (-m) )
  **  (store_Z v m )
) \/
(
forall (n: Z) (m: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
|--
  “ ((Zabs ((-size))) <= retval) ”
  &&  “ (same_sign (-m) (-size) ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs ((-size))) retval )
  **  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs ((-m))) (Zabs ((-size))) )
).

Definition mpz_neg_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
|--
  “ ((Zabs ((-size))) <= retval) ”
.

Definition mpz_neg_return_wit_1_split_goal_2 :=
forall (n: Z) (m: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
|--
  “ (same_sign (-m) (-size) ) ”
.

Definition mpz_neg_return_wit_1_split_goal_spatial :=
forall (n: Z) (m: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs ((-size))) retval )
  **  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs ((-m))) (Zabs ((-size))) )
.

Definition mpz_neg_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) ,
  (store_Z u n )
  **  (store_Z v m )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z u n )
.

Definition mpz_neg_partial_solve_wit_2_pure :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign m size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  (store_Z u n )
|--
  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
) \/
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  (store_Z u n )
|--
  “ (INT_MIN < size) ”
).

Definition mpz_neg_partial_solve_wit_2_pure_split_goal_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  (store_Z u n )
|--
  “ (INT_MIN < size) ”
.

Definition mpz_neg_partial_solve_wit_2_aux :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign m size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z u n )
|--
  “ (INT_MIN < size) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z u n )
.

Definition mpz_neg_partial_solve_wit_2 := mpz_neg_partial_solve_wit_2_pure -> mpz_neg_partial_solve_wit_2_aux.

Definition mpz_neg_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (same_sign m size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z u n )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign n size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (n)) (Zabs (size_2)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_neg_partial_solve_wit_4 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign n size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign m size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (n)) (Zabs (size_2)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (same_sign n size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (n)) (Zabs (size_2)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_neg_partial_solve_wit_5_pure :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign n size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign m size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((( &( "digits" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (retval >= 0) ”
) \/
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (size_2 <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (cap >= INT_MIN)) (PreH7 : (size >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (size_2 >= INT_MIN)) (PreH10 : (cap_2 >= INT_MIN)) (PreH11 : (same_sign n size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign m size )) (PreH15 : ((Zabs (size)) <= cap)),
  ((( &( "digits" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (retval >= 0) ”
).

Definition mpz_neg_partial_solve_wit_5_pure_split_goal_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (size_2 <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (cap >= INT_MIN)) (PreH7 : (size >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (size_2 >= INT_MIN)) (PreH10 : (cap_2 >= INT_MIN)) (PreH11 : (same_sign n size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign m size )) (PreH15 : ((Zabs (size)) <= cap)),
  ((( &( "digits" ) )) # Ptr  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (retval >= 0) ”
.

Definition mpz_neg_partial_solve_wit_5_aux :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign n size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign m size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (retval >= 0) ”
  &&  “ (same_sign n size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_neg_partial_solve_wit_5 := mpz_neg_partial_solve_wit_5_pure -> mpz_neg_partial_solve_wit_5_aux.

Definition mpz_neg_partial_solve_wit_6 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (same_sign n size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign m size )) (PreH5 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_full retval_2 retval )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) ) ”
  &&  “ (same_sign n size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (UIntArray.undef_full retval_2 retval )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_neg_default_entail_exported :=
  SimpleC.EE.Applications_human.minigmp.mpz_neg_h_program_spec.Specs.mpz_neg.requires_exported_from_default
    (CEnv := mpz_neg_c_program.ProgramCEnv) (I := mpz_neg_c_program_spec.Specs.mpz_neg.instance_default (CEnv := mpz_neg_c_program.ProgramCEnv)).
Module Type VC_Correct.

Include gmp_Strategy_Correct.

Axiom proof_of_mpz_neg_safety_wit_1 : mpz_neg_safety_wit_1.
Axiom proof_of_mpz_neg_return_wit_1 : mpz_neg_return_wit_1.
Axiom proof_of_mpz_neg_partial_solve_wit_1 : mpz_neg_partial_solve_wit_1.
Axiom proof_of_mpz_neg_partial_solve_wit_2_pure : mpz_neg_partial_solve_wit_2_pure.
Axiom proof_of_mpz_neg_partial_solve_wit_2 : mpz_neg_partial_solve_wit_2.
Axiom proof_of_mpz_neg_partial_solve_wit_3 : mpz_neg_partial_solve_wit_3.
Axiom proof_of_mpz_neg_partial_solve_wit_4 : mpz_neg_partial_solve_wit_4.
Axiom proof_of_mpz_neg_partial_solve_wit_5_pure : mpz_neg_partial_solve_wit_5_pure.
Axiom proof_of_mpz_neg_partial_solve_wit_5 : mpz_neg_partial_solve_wit_5.
Axiom proof_of_mpz_neg_partial_solve_wit_6 : mpz_neg_partial_solve_wit_6.
Axiom proof_of_mpz_neg_default_entail_exported : mpz_neg_default_entail_exported.

End VC_Correct.
