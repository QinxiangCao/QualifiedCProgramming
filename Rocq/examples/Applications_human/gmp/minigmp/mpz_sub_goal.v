From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_sub_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_sub_c_program_spec.
Import mpz_sub_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_sub -----*)

Definition mpz_sub_safety_wit_1_nonalias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sub_safety_wit_2_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (zb)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (za)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rn" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sub_safety_wit_3_nonalias :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign n size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : ((Z.lxor size size_2) >= 0)) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sub_safety_wit_4_nonalias :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
) \/
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
).

Definition mpz_sub_safety_wit_4_nonalias_split_goal_1 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
.

Definition mpz_sub_safety_wit_5_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (r = a)) (PreH2 : (0 <= cap)) (PreH3 : (cap <= INT_MAX)) (PreH4 : ((Zabs (rn_v)) <= cap)) (PreH5 : ((Zabs (bsize)) <= bcap)) (PreH6 : ((Z.lxor old_size bsize) >= 0)) (PreH7 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH8 : (same_sign za old_size )) (PreH9 : (same_sign zb bsize )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rn" ) )) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sub_safety_wit_6_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) >= 0)) (PreH8 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rn" ) )) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (rn_v <> (INT_MIN)) ”
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) >= 0)) (PreH8 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rn" ) )) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (rn_v <> (INT_MIN)) ”
).

Definition mpz_sub_safety_wit_6_r_eq_a_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) >= 0)) (PreH8 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rn" ) )) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (rn_v <> (INT_MIN)) ”
.

Definition mpz_sub_safety_wit_7_nonalias :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign n size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : ((Z.lxor size size_2) < 0)) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign n size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sub_safety_wit_8_nonalias :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
) \/
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
).

Definition mpz_sub_safety_wit_8_nonalias_split_goal_1 :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
  **  ((( &( "rn" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (retval <> (INT_MIN)) ”
.

Definition mpz_sub_safety_wit_9_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (r = a)) (PreH2 : (0 <= cap)) (PreH3 : (cap <= INT_MAX)) (PreH4 : ((Zabs (rn_v)) <= cap)) (PreH5 : ((Zabs (bsize)) <= bcap)) (PreH6 : ((Z.lxor old_size bsize) < 0)) (PreH7 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH8 : (same_sign za old_size )) (PreH9 : (same_sign zb bsize )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rn" ) )) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sub_safety_wit_10_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) < 0)) (PreH8 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rn" ) )) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (rn_v <> (INT_MIN)) ”
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) < 0)) (PreH8 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rn" ) )) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (rn_v <> (INT_MIN)) ”
).

Definition mpz_sub_safety_wit_10_r_eq_a_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) < 0)) (PreH8 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rn" ) )) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (rn_v <> (INT_MIN)) ”
.

Definition mpz_sub_entail_wit_1_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z)  (PreH1 : ((Z.lxor size size_2) >= 0)) (PreH2 : (same_sign zb size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign za size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (r = a)),
  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) retval )
  **  (store_Z b zb )
|--
  EX (ptr: Z)  (old_size: Z)  (cap_3: Z)  (bptr: Z)  (bsize: Z)  (bcap: Z) ,
  “ (r = a) ”
  &&  “ (0 <= cap_3) ”
  &&  “ (cap_3 <= INT_MAX) ”
  &&  “ ((Zabs (retval)) <= cap_3) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ ((Z.lxor old_size bsize) >= 0) ”
  &&  “ (same_sign ((Zabs (za)) - (Zabs (zb)) ) retval ) ”
  &&  “ (same_sign za old_size ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (retval)) )
  **  (UIntArray.undef_seg ptr (Zabs (retval)) cap_3 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign zb size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : ((Z.lxor size size_2) >= 0)) (PreH4 : (same_sign zb size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign za size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (r = a)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zb)) (Zabs (size_3)) )
  **  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) retval )
|--
  EX (ptr_2: Z)  (old_size: Z)  (cap_4: Z) ,
  “ (r = a) ”
  &&  “ (0 <= cap_4) ”
  &&  “ (cap_4 <= INT_MAX) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor old_size size_3) >= 0) ”
  &&  “ (same_sign ((Zabs (za)) - (Zabs (zb)) ) retval ) ”
  &&  “ (same_sign za old_size ) ”
  &&  “ (same_sign zb size_3 ) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (retval)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zb)) (Zabs (size_3)) )
).

Definition mpz_sub_entail_wit_2_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z)  (PreH1 : ((Z.lxor size size_2) < 0)) (PreH2 : (same_sign zb size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign za size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (r = a)),
  (store_Z_with_old_size a za ((Zabs (za)) + (Zabs (zb)) ) retval )
  **  (store_Z b zb )
|--
  EX (ptr: Z)  (old_size: Z)  (cap_3: Z)  (bptr: Z)  (bsize: Z)  (bcap: Z) ,
  “ (r = a) ”
  &&  “ (0 <= cap_3) ”
  &&  “ (cap_3 <= INT_MAX) ”
  &&  “ ((Zabs (retval)) <= cap_3) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ ((Z.lxor old_size bsize) < 0) ”
  &&  “ (same_sign ((Zabs (za)) + (Zabs (zb)) ) retval ) ”
  &&  “ (same_sign za old_size ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (retval)) )
  **  (UIntArray.undef_seg ptr (Zabs (retval)) cap_3 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign zb size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : ((Z.lxor size size_2) < 0)) (PreH4 : (same_sign zb size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign za size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (r = a)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zb)) (Zabs (size_3)) )
  **  (store_Z_with_old_size a za ((Zabs (za)) + (Zabs (zb)) ) retval )
|--
  EX (ptr_2: Z)  (old_size: Z)  (cap_4: Z) ,
  “ (r = a) ”
  &&  “ (0 <= cap_4) ”
  &&  “ (cap_4 <= INT_MAX) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor old_size size_3) < 0) ”
  &&  “ (same_sign ((Zabs (za)) + (Zabs (zb)) ) retval ) ”
  &&  “ (same_sign za old_size ) ”
  &&  “ (same_sign zb size_3 ) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (mpd_store_Z_compact UINT_MOD ptr_2 ((Zabs (za)) + (Zabs (zb)) ) (Zabs (retval)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zb)) (Zabs (size_3)) )
).

Definition mpz_sub_return_wit_1_nonalias :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> retval)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) retval ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_sub_return_wit_1_nonalias_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) retval ) ”
.

Definition mpz_sub_return_wit_1_nonalias_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_sub_return_wit_2_nonalias :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-retval))
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
  &&  “ (same_sign (n - m ) (-retval) ) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_sub_return_wit_2_nonalias_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
.

Definition mpz_sub_return_wit_2_nonalias_split_goal_2 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) (-retval) ) ”
.

Definition mpz_sub_return_wit_2_nonalias_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) - (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) >= 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_sub_return_wit_3_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size >= 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) >= 0)) (PreH8 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  (store_Z a (za - zb ) )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (rn_v <= INT_MAX)) (PreH2 : (rn_v >= INT_MIN)) (PreH3 : (old_size >= 0)) (PreH4 : (r = a)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : ((Zabs (rn_v)) <= cap)) (PreH8 : ((Zabs (bsize)) <= bcap)) (PreH9 : ((Z.lxor old_size bsize) >= 0)) (PreH10 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH11 : (same_sign za old_size )) (PreH12 : (same_sign zb bsize )),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rn_v)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
|--
  EX (size: Z) ,
  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (same_sign (za - zb ) size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((za - zb ))) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
).

Definition mpz_sub_return_wit_4_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) >= 0)) (PreH8 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-rn_v))
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  (store_Z a (za - zb ) )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : ((-rn_v) <= INT_MAX)) (PreH2 : ((-rn_v) >= INT_MIN)) (PreH3 : (old_size < 0)) (PreH4 : (r = a)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : ((Zabs (rn_v)) <= cap)) (PreH8 : ((Zabs (bsize)) <= bcap)) (PreH9 : ((Z.lxor old_size bsize) >= 0)) (PreH10 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH11 : (same_sign za old_size )) (PreH12 : (same_sign zb bsize )),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-rn_v))
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
|--
  EX (size: Z) ,
  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (same_sign (za - zb ) size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((za - zb ))) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
).

Definition mpz_sub_return_wit_5_nonalias :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> retval)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) retval ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_sub_return_wit_5_nonalias_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) retval ) ”
.

Definition mpz_sub_return_wit_5_nonalias_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 >= 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_sub_return_wit_6_nonalias :=
(
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-retval))
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r (n - m ) )
) \/
(
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
  &&  “ (same_sign (n - m ) (-retval) ) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
).

Definition mpz_sub_return_wit_6_nonalias_split_goal_1 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ ((Zabs ((-retval))) <= cap_4) ”
.

Definition mpz_sub_return_wit_6_nonalias_split_goal_2 :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  “ (same_sign (n - m ) (-retval) ) ”
.

Definition mpz_sub_return_wit_6_nonalias_split_goal_spatial :=
forall (n: Z) (m: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z) (ptr_2: Z) (cap_4: Z)  (PreH1 : (same_sign ((Zabs (n)) + (Zabs (m)) ) retval )) (PreH2 : ((Zabs (retval)) <= cap_4)) (PreH3 : (size_3 < 0)) (PreH4 : (same_sign n size_3 )) (PreH5 : ((Zabs (size_3)) <= cap_3)) (PreH6 : ((Z.lxor size size_2) < 0)) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
|--
  (UIntArray.undef_seg ptr_2 (Zabs ((-retval))) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((n - m ))) (Zabs ((-retval))) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  (store_Z b m )
.

Definition mpz_sub_return_wit_7_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size >= 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) < 0)) (PreH8 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rn_v)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  (store_Z a (za - zb ) )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (rn_v <= INT_MAX)) (PreH2 : (rn_v >= INT_MIN)) (PreH3 : (old_size >= 0)) (PreH4 : (r = a)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : ((Zabs (rn_v)) <= cap)) (PreH8 : ((Zabs (bsize)) <= bcap)) (PreH9 : ((Z.lxor old_size bsize) < 0)) (PreH10 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH11 : (same_sign za old_size )) (PreH12 : (same_sign zb bsize )),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rn_v)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
|--
  EX (size: Z) ,
  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (same_sign (za - zb ) size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((za - zb ))) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
).

Definition mpz_sub_return_wit_8_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) < 0)) (PreH8 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-rn_v))
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  (store_Z a (za - zb ) )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : ((-rn_v) <= INT_MAX)) (PreH2 : ((-rn_v) >= INT_MIN)) (PreH3 : (old_size < 0)) (PreH4 : (r = a)) (PreH5 : (0 <= cap)) (PreH6 : (cap <= INT_MAX)) (PreH7 : ((Zabs (rn_v)) <= cap)) (PreH8 : ((Zabs (bsize)) <= bcap)) (PreH9 : ((Z.lxor old_size bsize) < 0)) (PreH10 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH11 : (same_sign za old_size )) (PreH12 : (same_sign zb bsize )),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (-rn_v))
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
|--
  EX (size: Z) ,
  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (same_sign (za - zb ) size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((za - zb ))) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
).

Definition mpz_sub_partial_solve_wit_1_nonalias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) ,
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_sub_partial_solve_wit_2_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = a)),
  (store_Z a za )
  **  (store_Z b zb )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign za size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (r = a) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (za)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b zb )
.

Definition mpz_sub_partial_solve_wit_3_nonalias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_sub_partial_solve_wit_4_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign za size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (r = a)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (za)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b zb )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign zb size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign za size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (r = a) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (zb)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (za)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_sub_partial_solve_wit_5_nonalias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : ((Z.lxor size size_2) >= 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_sub_partial_solve_wit_6_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : ((Z.lxor size size_2) >= 0)) (PreH2 : (same_sign zb size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign za size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (r = a)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (zb)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (za)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (r = a) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign zb size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign za size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (r = a) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
.

Definition mpz_sub_partial_solve_wit_7_nonalias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : ((Z.lxor size size_2) < 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_sub_partial_solve_wit_8_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : ((Z.lxor size size_2) < 0)) (PreH2 : (same_sign zb size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign za size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (r = a)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (zb)) (Zabs (size_2)) )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (za)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (r = a) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign zb size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign za size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (r = a) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
.

Definition mpz_sub_partial_solve_wit_9_nonalias :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z)  (PreH1 : ((Z.lxor size size_2) >= 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
.

Definition mpz_sub_partial_solve_wit_10_nonalias :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 >= 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) - (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 >= 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_sub_partial_solve_wit_11_nonalias :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) >= 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) - (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 < 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) >= 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) - (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_sub_partial_solve_wit_12_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size >= 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) >= 0)) (PreH8 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (old_size >= 0) ”
  &&  “ (r = a) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (rn_v)) <= cap) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ ((Z.lxor old_size bsize) >= 0) ”
  &&  “ (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v ) ”
  &&  “ (same_sign za old_size ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
.

Definition mpz_sub_partial_solve_wit_13_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) >= 0)) (PreH8 : (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (old_size < 0) ”
  &&  “ (r = a) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (rn_v)) <= cap) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ ((Z.lxor old_size bsize) >= 0) ”
  &&  “ (same_sign ((Zabs (za)) - (Zabs (zb)) ) rn_v ) ”
  &&  “ (same_sign za old_size ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (((Zabs (za)) - (Zabs (zb)) ))) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
.

Definition mpz_sub_partial_solve_wit_14_nonalias :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z)  (PreH1 : ((Z.lxor size size_2) < 0)) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
.

Definition mpz_sub_partial_solve_wit_15_nonalias :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 >= 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) + (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 >= 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_sub_partial_solve_wit_16_nonalias :=
forall (n: Z) (m: Z) (r: Z) (a: Z) (b: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (retval: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 < 0)) (PreH2 : (same_sign n size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : ((Z.lxor size size_2) < 0)) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) + (Zabs (m)) ) retval )
|--
  EX (ptr_2: Z)  (cap_4: Z) ,
  “ (same_sign ((Zabs (n)) + (Zabs (m)) ) retval ) ”
  &&  “ ((Zabs (retval)) <= cap_4) ”
  &&  “ (size_3 < 0) ”
  &&  “ (same_sign n size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ ((Z.lxor size size_2) < 0) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr_2 (Zabs (retval)) cap_4 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (((Zabs (n)) + (Zabs (m)) ))) (Zabs (retval)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_4)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size_3)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z b m )
.

Definition mpz_sub_partial_solve_wit_17_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size >= 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) < 0)) (PreH8 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (old_size >= 0) ”
  &&  “ (r = a) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (rn_v)) <= cap) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ ((Z.lxor old_size bsize) < 0) ”
  &&  “ (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v ) ”
  &&  “ (same_sign za old_size ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
.

Definition mpz_sub_partial_solve_wit_18_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (old_size: Z) (cap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rn_v: Z)  (PreH1 : (old_size < 0)) (PreH2 : (r = a)) (PreH3 : (0 <= cap)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (rn_v)) <= cap)) (PreH6 : ((Zabs (bsize)) <= bcap)) (PreH7 : ((Z.lxor old_size bsize) < 0)) (PreH8 : (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v )) (PreH9 : (same_sign za old_size )) (PreH10 : (same_sign zb bsize )),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> old_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (old_size < 0) ”
  &&  “ (r = a) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (rn_v)) <= cap) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ ((Z.lxor old_size bsize) < 0) ”
  &&  “ (same_sign ((Zabs (za)) + (Zabs (zb)) ) rn_v ) ”
  &&  “ (same_sign za old_size ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr ((Zabs (za)) + (Zabs (zb)) ) (Zabs (rn_v)) )
  **  (UIntArray.undef_seg ptr (Zabs (rn_v)) cap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_sub_safety_wit_1_nonalias : mpz_sub_safety_wit_1_nonalias.
Axiom proof_of_mpz_sub_safety_wit_2_r_eq_a : mpz_sub_safety_wit_2_r_eq_a.
Axiom proof_of_mpz_sub_safety_wit_3_nonalias : mpz_sub_safety_wit_3_nonalias.
Axiom proof_of_mpz_sub_safety_wit_4_nonalias : mpz_sub_safety_wit_4_nonalias.
Axiom proof_of_mpz_sub_safety_wit_5_r_eq_a : mpz_sub_safety_wit_5_r_eq_a.
Axiom proof_of_mpz_sub_safety_wit_6_r_eq_a : mpz_sub_safety_wit_6_r_eq_a.
Axiom proof_of_mpz_sub_safety_wit_7_nonalias : mpz_sub_safety_wit_7_nonalias.
Axiom proof_of_mpz_sub_safety_wit_8_nonalias : mpz_sub_safety_wit_8_nonalias.
Axiom proof_of_mpz_sub_safety_wit_9_r_eq_a : mpz_sub_safety_wit_9_r_eq_a.
Axiom proof_of_mpz_sub_safety_wit_10_r_eq_a : mpz_sub_safety_wit_10_r_eq_a.
Axiom proof_of_mpz_sub_entail_wit_1_r_eq_a : mpz_sub_entail_wit_1_r_eq_a.
Axiom proof_of_mpz_sub_entail_wit_2_r_eq_a : mpz_sub_entail_wit_2_r_eq_a.
Axiom proof_of_mpz_sub_return_wit_1_nonalias : mpz_sub_return_wit_1_nonalias.
Axiom proof_of_mpz_sub_return_wit_2_nonalias : mpz_sub_return_wit_2_nonalias.
Axiom proof_of_mpz_sub_return_wit_3_r_eq_a : mpz_sub_return_wit_3_r_eq_a.
Axiom proof_of_mpz_sub_return_wit_4_r_eq_a : mpz_sub_return_wit_4_r_eq_a.
Axiom proof_of_mpz_sub_return_wit_5_nonalias : mpz_sub_return_wit_5_nonalias.
Axiom proof_of_mpz_sub_return_wit_6_nonalias : mpz_sub_return_wit_6_nonalias.
Axiom proof_of_mpz_sub_return_wit_7_r_eq_a : mpz_sub_return_wit_7_r_eq_a.
Axiom proof_of_mpz_sub_return_wit_8_r_eq_a : mpz_sub_return_wit_8_r_eq_a.
Axiom proof_of_mpz_sub_partial_solve_wit_1_nonalias : mpz_sub_partial_solve_wit_1_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_2_r_eq_a : mpz_sub_partial_solve_wit_2_r_eq_a.
Axiom proof_of_mpz_sub_partial_solve_wit_3_nonalias : mpz_sub_partial_solve_wit_3_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_4_r_eq_a : mpz_sub_partial_solve_wit_4_r_eq_a.
Axiom proof_of_mpz_sub_partial_solve_wit_5_nonalias : mpz_sub_partial_solve_wit_5_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_6_r_eq_a : mpz_sub_partial_solve_wit_6_r_eq_a.
Axiom proof_of_mpz_sub_partial_solve_wit_7_nonalias : mpz_sub_partial_solve_wit_7_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_8_r_eq_a : mpz_sub_partial_solve_wit_8_r_eq_a.
Axiom proof_of_mpz_sub_partial_solve_wit_9_nonalias : mpz_sub_partial_solve_wit_9_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_10_nonalias : mpz_sub_partial_solve_wit_10_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_11_nonalias : mpz_sub_partial_solve_wit_11_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_12_r_eq_a : mpz_sub_partial_solve_wit_12_r_eq_a.
Axiom proof_of_mpz_sub_partial_solve_wit_13_r_eq_a : mpz_sub_partial_solve_wit_13_r_eq_a.
Axiom proof_of_mpz_sub_partial_solve_wit_14_nonalias : mpz_sub_partial_solve_wit_14_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_15_nonalias : mpz_sub_partial_solve_wit_15_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_16_nonalias : mpz_sub_partial_solve_wit_16_nonalias.
Axiom proof_of_mpz_sub_partial_solve_wit_17_r_eq_a : mpz_sub_partial_solve_wit_17_r_eq_a.
Axiom proof_of_mpz_sub_partial_solve_wit_18_r_eq_a : mpz_sub_partial_solve_wit_18_r_eq_a.

End VC_Correct.
