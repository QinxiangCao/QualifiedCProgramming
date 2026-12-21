From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_sub_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_sub_c_program_spec.
Import mpz_abs_sub_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_abs_sub -----*)

Definition mpz_abs_sub_safety_wit_1_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Zabs (za)) < (Zabs (zb)))) (PreH2 : (retval_3 = (-1))) (PreH3 : (retval_2 = (Zabs (bsize)))) (PreH4 : (retval = (Zabs (rsize)))) (PreH5 : (r = a)) (PreH6 : (INT_MIN < rsize)) (PreH7 : (rsize <= INT_MAX)) (PreH8 : (INT_MIN < bsize)) (PreH9 : (bsize <= INT_MAX)) (PreH10 : (0 <= rcap)) (PreH11 : (rcap <= INT_MAX)) (PreH12 : (0 <= bcap)) (PreH13 : (bcap <= INT_MAX)) (PreH14 : ((Zabs (rsize)) <= rcap)) (PreH15 : (same_sign za rsize )) (PreH16 : ((Zabs (bsize)) <= bcap)) (PreH17 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_2_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Zabs (za)) = (Zabs (zb)))) (PreH2 : (retval_3 = 0)) (PreH3 : (retval_2 = (Zabs (bsize)))) (PreH4 : (retval = (Zabs (rsize)))) (PreH5 : (r = a)) (PreH6 : (INT_MIN < rsize)) (PreH7 : (rsize <= INT_MAX)) (PreH8 : (INT_MIN < bsize)) (PreH9 : (bsize <= INT_MAX)) (PreH10 : (0 <= rcap)) (PreH11 : (rcap <= INT_MAX)) (PreH12 : (0 <= bcap)) (PreH13 : (bcap <= INT_MAX)) (PreH14 : ((Zabs (rsize)) <= rcap)) (PreH15 : (same_sign za rsize )) (PreH16 : ((Zabs (bsize)) <= bcap)) (PreH17 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_3_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Zabs (za)) > (Zabs (zb)))) (PreH2 : (retval_3 = 1)) (PreH3 : (retval_2 = (Zabs (bsize)))) (PreH4 : (retval = (Zabs (rsize)))) (PreH5 : (r = a)) (PreH6 : (INT_MIN < rsize)) (PreH7 : (rsize <= INT_MAX)) (PreH8 : (INT_MIN < bsize)) (PreH9 : (bsize <= INT_MAX)) (PreH10 : (0 <= rcap)) (PreH11 : (rcap <= INT_MAX)) (PreH12 : (0 <= bcap)) (PreH13 : (bcap <= INT_MAX)) (PreH14 : ((Zabs (rsize)) <= rcap)) (PreH15 : (same_sign za rsize )) (PreH16 : ((Zabs (bsize)) <= bcap)) (PreH17 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_4_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Zabs (n)) < (Zabs (m)))) (PreH2 : (retval_3 = (-1))) (PreH3 : (retval_2 = (Zabs (size_2)))) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_5_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Zabs (n)) = (Zabs (m)))) (PreH2 : (retval_3 = 0)) (PreH3 : (retval_2 = (Zabs (size_2)))) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_6_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((Zabs (n)) > (Zabs (m)))) (PreH2 : (retval_3 = 1)) (PreH3 : (retval_2 = (Zabs (size_2)))) (PreH4 : (same_sign m size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (same_sign n size )) (PreH8 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_7_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((Zabs (za)) < (Zabs (zb)))) (PreH3 : (retval_3 = (-1))) (PreH4 : (retval_2 = (Zabs (bsize)))) (PreH5 : (retval = (Zabs (rsize)))) (PreH6 : (r = a)) (PreH7 : (INT_MIN < rsize)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (INT_MIN < bsize)) (PreH10 : (bsize <= INT_MAX)) (PreH11 : (0 <= rcap)) (PreH12 : (rcap <= INT_MAX)) (PreH13 : (0 <= bcap)) (PreH14 : (bcap <= INT_MAX)) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (same_sign za rsize )) (PreH17 : ((Zabs (bsize)) <= bcap)) (PreH18 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_8_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((Zabs (za)) = (Zabs (zb)))) (PreH3 : (retval_3 = 0)) (PreH4 : (retval_2 = (Zabs (bsize)))) (PreH5 : (retval = (Zabs (rsize)))) (PreH6 : (r = a)) (PreH7 : (INT_MIN < rsize)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (INT_MIN < bsize)) (PreH10 : (bsize <= INT_MAX)) (PreH11 : (0 <= rcap)) (PreH12 : (rcap <= INT_MAX)) (PreH13 : (0 <= bcap)) (PreH14 : (bcap <= INT_MAX)) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (same_sign za rsize )) (PreH17 : ((Zabs (bsize)) <= bcap)) (PreH18 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_9_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((Zabs (za)) > (Zabs (zb)))) (PreH3 : (retval_3 = 1)) (PreH4 : (retval_2 = (Zabs (bsize)))) (PreH5 : (retval = (Zabs (rsize)))) (PreH6 : (r = a)) (PreH7 : (INT_MIN < rsize)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (INT_MIN < bsize)) (PreH10 : (bsize <= INT_MAX)) (PreH11 : (0 <= rcap)) (PreH12 : (rcap <= INT_MAX)) (PreH13 : (0 <= bcap)) (PreH14 : (bcap <= INT_MAX)) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (same_sign za rsize )) (PreH17 : ((Zabs (bsize)) <= bcap)) (PreH18 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_10_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((Zabs (n)) < (Zabs (m)))) (PreH3 : (retval_3 = (-1))) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_11_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((Zabs (n)) = (Zabs (m)))) (PreH3 : (retval_3 = 0)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_12_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (retval_3 = 1)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_13_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((Zabs (za)) < (Zabs (zb)))) (PreH3 : (retval_3 = (-1))) (PreH4 : (retval_2 = (Zabs (bsize)))) (PreH5 : (retval = (Zabs (rsize)))) (PreH6 : (r = a)) (PreH7 : (INT_MIN < rsize)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (INT_MIN < bsize)) (PreH10 : (bsize <= INT_MAX)) (PreH11 : (0 <= rcap)) (PreH12 : (rcap <= INT_MAX)) (PreH13 : (0 <= bcap)) (PreH14 : (bcap <= INT_MAX)) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (same_sign za rsize )) (PreH17 : ((Zabs (bsize)) <= bcap)) (PreH18 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_14_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((Zabs (za)) = (Zabs (zb)))) (PreH3 : (retval_3 = 0)) (PreH4 : (retval_2 = (Zabs (bsize)))) (PreH5 : (retval = (Zabs (rsize)))) (PreH6 : (r = a)) (PreH7 : (INT_MIN < rsize)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (INT_MIN < bsize)) (PreH10 : (bsize <= INT_MAX)) (PreH11 : (0 <= rcap)) (PreH12 : (rcap <= INT_MAX)) (PreH13 : (0 <= bcap)) (PreH14 : (bcap <= INT_MAX)) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (same_sign za rsize )) (PreH17 : ((Zabs (bsize)) <= bcap)) (PreH18 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_15_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((Zabs (n)) < (Zabs (m)))) (PreH3 : (retval_3 = (-1))) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_16_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= 0)) (PreH2 : ((Zabs (n)) = (Zabs (m)))) (PreH3 : (retval_3 = 0)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_17_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (za)) < (Zabs (zb)))) (PreH4 : (retval_3 = (-1))) (PreH5 : (retval_2 = (Zabs (bsize)))) (PreH6 : (retval = (Zabs (rsize)))) (PreH7 : (r = a)) (PreH8 : (INT_MIN < rsize)) (PreH9 : (rsize <= INT_MAX)) (PreH10 : (INT_MIN < bsize)) (PreH11 : (bsize <= INT_MAX)) (PreH12 : (0 <= rcap)) (PreH13 : (rcap <= INT_MAX)) (PreH14 : (0 <= bcap)) (PreH15 : (bcap <= INT_MAX)) (PreH16 : ((Zabs (rsize)) <= rcap)) (PreH17 : (same_sign za rsize )) (PreH18 : ((Zabs (bsize)) <= bcap)) (PreH19 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_18_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (za)) = (Zabs (zb)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (bsize)))) (PreH6 : (retval = (Zabs (rsize)))) (PreH7 : (r = a)) (PreH8 : (INT_MIN < rsize)) (PreH9 : (rsize <= INT_MAX)) (PreH10 : (INT_MIN < bsize)) (PreH11 : (bsize <= INT_MAX)) (PreH12 : (0 <= rcap)) (PreH13 : (rcap <= INT_MAX)) (PreH14 : (0 <= bcap)) (PreH15 : (bcap <= INT_MAX)) (PreH16 : ((Zabs (rsize)) <= rcap)) (PreH17 : (same_sign za rsize )) (PreH18 : ((Zabs (bsize)) <= bcap)) (PreH19 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_19_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (retval_3 = (-1))) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_20_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ False ”
.

Definition mpz_abs_sub_safety_wit_21_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= bn)) (PreH3 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH4 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH5 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH6 : (cmp < 0)) (PreH7 : (cmp <= 0)) (PreH8 : ((Zabs (n)) < (Zabs (m)))) (PreH9 : (cmp = (-1))) (PreH10 : (bn = (Zabs (b__mp_size)))) (PreH11 : (same_sign m b__mp_size )) (PreH12 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH13 : (an = (Zabs (a__mp_size)))) (PreH14 : (same_sign n a__mp_size )) (PreH15 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH16 : (same_sign l rsize )) (PreH17 : ((Zabs (rsize)) <= rcap)) (PreH18 : (rcap >= 0)) (PreH19 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH20 : (r__mp_d = rp)) (PreH21 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH22 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (retval_2 <> (INT_MIN)) ”
.

Definition mpz_abs_sub_safety_wit_22_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= bn)) (PreH3 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (zb)) - (Zabs (za)) ))) (PreH4 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH5 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH6 : (cmp < 0)) (PreH7 : ((Zabs (za)) < (Zabs (zb)))) (PreH8 : (cmp = (-1))) (PreH9 : (an = (Zabs (rsize)))) (PreH10 : (bn = (Zabs (bsize)))) (PreH11 : (same_sign za rsize )) (PreH12 : (same_sign zb bsize )) (PreH13 : ((Zabs (rsize)) <= rcap_new)) (PreH14 : (0 <= rcap_new)) (PreH15 : (rcap_new <= INT_MAX)) (PreH16 : ((Zabs (bsize)) <= bcap)) (PreH17 : (bn <= rcap_new)) (PreH18 : (a_2 = r)) (PreH19 : (r = a)),
  (mpd_store_Z_compact UINT_MOD rptr_new val_r_out retval_2 )
  **  (UIntArray.undef_seg rptr_new retval_2 bn )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (retval_2 <> (INT_MIN)) ”
.

Definition mpz_abs_sub_safety_wit_23_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (za)) = (Zabs (zb)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (bsize)))) (PreH6 : (retval = (Zabs (rsize)))) (PreH7 : (r = a)) (PreH8 : (INT_MIN < rsize)) (PreH9 : (rsize <= INT_MAX)) (PreH10 : (INT_MIN < bsize)) (PreH11 : (bsize <= INT_MAX)) (PreH12 : (0 <= rcap)) (PreH13 : (rcap <= INT_MAX)) (PreH14 : (0 <= bcap)) (PreH15 : (bcap <= INT_MAX)) (PreH16 : ((Zabs (rsize)) <= rcap)) (PreH17 : (same_sign za rsize )) (PreH18 : ((Zabs (bsize)) <= bcap)) (PreH19 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_safety_wit_24_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |-> retval_3)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_abs_sub_entail_wit_1_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = a)),
  (store_Z a za )
  **  (store_Z b zb )
|--
  EX (rptr: Z)  (rsize: Z)  (rcap: Z)  (bptr: Z)  (bsize: Z)  (bcap: Z) ,
  “ (r = a) ”
  &&  “ (INT_MIN < rsize) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (INT_MIN < bsize) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (0 <= bcap) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (same_sign zb bsize ) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  TT && emp 
|--
  “ (cap_2 <= INT_MAX) ”
  &&  “ (0 <= cap_2) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (0 <= cap) ”
  &&  “ (size_2 <= INT_MAX) ”
  &&  “ (INT_MIN < size_2) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
  &&  emp
).

Definition mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  (cap_2 <= INT_MAX)
.

Definition mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_2 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  (0 <= cap_2)
.

Definition mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_3 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  (cap <= INT_MAX)
.

Definition mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_4 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  (0 <= cap)
.

Definition mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_5 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  (size_2 <= INT_MAX)
.

Definition mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_6 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  (INT_MIN < size_2)
.

Definition mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_7 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  (size <= INT_MAX)
.

Definition mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_8 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (r = a)),
  (INT_MIN < size)
.

Definition mpz_abs_sub_entail_wit_2_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((Zabs (za)) > (Zabs (zb)))) (PreH3 : (retval_3 = 1)) (PreH4 : (retval_2 = (Zabs (bsize)))) (PreH5 : (retval = (Zabs (rsize)))) (PreH6 : (r = a)) (PreH7 : (INT_MIN < rsize)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (INT_MIN < bsize)) (PreH10 : (bsize <= INT_MAX)) (PreH11 : (0 <= rcap)) (PreH12 : (rcap <= INT_MAX)) (PreH13 : (0 <= bcap)) (PreH14 : (bcap <= INT_MAX)) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (same_sign za rsize )) (PreH17 : ((Zabs (bsize)) <= bcap)) (PreH18 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (retval_3 > 0) ”
  &&  “ ((Zabs (za)) > (Zabs (zb))) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (retval = (Zabs (rsize))) ”
  &&  “ (retval_2 = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  (UIntArray.undef_seg bptr retval_2 bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (rcap >= INT_MIN)) (PreH2 : (rsize >= INT_MIN)) (PreH3 : (retval_3 > 0)) (PreH4 : ((Zabs (za)) > (Zabs (zb)))) (PreH5 : (retval_3 = 1)) (PreH6 : (retval_2 = (Zabs (bsize)))) (PreH7 : (retval = (Zabs (rsize)))) (PreH8 : (r = a)) (PreH9 : (INT_MIN < rsize)) (PreH10 : (rsize <= INT_MAX)) (PreH11 : (INT_MIN < bsize)) (PreH12 : (bsize <= INT_MAX)) (PreH13 : (0 <= rcap)) (PreH14 : (rcap <= INT_MAX)) (PreH15 : (0 <= bcap)) (PreH16 : (bcap <= INT_MAX)) (PreH17 : ((Zabs (rsize)) <= rcap)) (PreH18 : (same_sign za rsize )) (PreH19 : ((Zabs (bsize)) <= bcap)) (PreH20 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
|--
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
).

Definition mpz_abs_sub_entail_wit_2_r_eq_a_split_goal_spatial :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (rcap >= INT_MIN)) (PreH2 : (rsize >= INT_MIN)) (PreH3 : (retval_3 > 0)) (PreH4 : ((Zabs (za)) > (Zabs (zb)))) (PreH5 : (retval_3 = 1)) (PreH6 : (retval_2 = (Zabs (bsize)))) (PreH7 : (retval = (Zabs (rsize)))) (PreH8 : (r = a)) (PreH9 : (INT_MIN < rsize)) (PreH10 : (rsize <= INT_MAX)) (PreH11 : (INT_MIN < bsize)) (PreH12 : (bsize <= INT_MAX)) (PreH13 : (0 <= rcap)) (PreH14 : (rcap <= INT_MAX)) (PreH15 : (0 <= bcap)) (PreH16 : (bcap <= INT_MAX)) (PreH17 : ((Zabs (rsize)) <= rcap)) (PreH18 : (same_sign za rsize )) (PreH19 : ((Zabs (bsize)) <= bcap)) (PreH20 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
|--
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
.

Definition mpz_abs_sub_entail_wit_3_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (za)) > (Zabs (zb)))) (PreH3 : (cmp = 1)) (PreH4 : (an = (Zabs (rsize)))) (PreH5 : (bn = (Zabs (bsize)))) (PreH6 : (same_sign za rsize )) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (rsize)) <= rcap)) (PreH9 : (0 <= rcap)) (PreH10 : (rcap <= INT_MAX)) (PreH11 : ((Zabs (bsize)) <= bcap)) (PreH12 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (1 <= an) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (cmp <= INT_MAX) ”
  &&  “ (bcap >= INT_MIN) ”
  &&  “ (bsize >= INT_MIN) ”
  &&  “ (rcap >= INT_MIN) ”
  &&  “ (rsize >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (cmp >= INT_MIN) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (za)) > (Zabs (zb))) ”
  &&  “ (cmp = 1) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp > 0)) (PreH15 : ((Zabs (za)) > (Zabs (zb)))) (PreH16 : (cmp = 1)) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (0 <= rcap)) (PreH23 : (rcap <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (r = a)),
  TT && emp 
|--
  “ (1 <= an) ”
  &&  emp
).

Definition mpz_abs_sub_entail_wit_3_r_eq_a_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp > 0)) (PreH15 : ((Zabs (za)) > (Zabs (zb)))) (PreH16 : (cmp = 1)) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (0 <= rcap)) (PreH23 : (rcap <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (r = a)),
  (1 <= an)
.

Definition mpz_abs_sub_entail_wit_4_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (1 <= an)) (PreH2 : (an <= INT_MAX)) (PreH3 : (bcap <= INT_MAX)) (PreH4 : (bsize <= INT_MAX)) (PreH5 : (rsize <= INT_MAX)) (PreH6 : (bn <= INT_MAX)) (PreH7 : (cmp <= INT_MAX)) (PreH8 : (bcap >= INT_MIN)) (PreH9 : (bsize >= INT_MIN)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (bn >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp > 0)) (PreH15 : ((Zabs (za)) > (Zabs (zb)))) (PreH16 : (cmp = 1)) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (0 <= rcap)) (PreH23 : (rcap <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (r = a)),
  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= bn) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (1 <= an) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (cmp <= INT_MAX) ”
  &&  “ (bcap >= INT_MIN) ”
  &&  “ (bsize >= INT_MIN) ”
  &&  “ (rcap >= INT_MIN) ”
  &&  “ (rsize >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (cmp >= INT_MIN) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (za)) > (Zabs (zb))) ”
  &&  “ (cmp = 1) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (an >= INT_MIN)) (PreH2 : (1 <= an)) (PreH3 : (an <= INT_MAX)) (PreH4 : (bcap <= INT_MAX)) (PreH5 : (bsize <= INT_MAX)) (PreH6 : (rsize <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (cmp <= INT_MAX)) (PreH9 : (bcap >= INT_MIN)) (PreH10 : (bsize >= INT_MIN)) (PreH11 : (rcap >= INT_MIN)) (PreH12 : (rsize >= INT_MIN)) (PreH13 : (bn >= INT_MIN)) (PreH14 : (cmp >= INT_MIN)) (PreH15 : (cmp > 0)) (PreH16 : ((Zabs (za)) > (Zabs (zb)))) (PreH17 : (cmp = 1)) (PreH18 : (an = (Zabs (rsize)))) (PreH19 : (bn = (Zabs (bsize)))) (PreH20 : (same_sign za rsize )) (PreH21 : (same_sign zb bsize )) (PreH22 : ((Zabs (rsize)) <= rcap)) (PreH23 : (0 <= rcap)) (PreH24 : (rcap <= INT_MAX)) (PreH25 : ((Zabs (bsize)) <= bcap)) (PreH26 : (r = a)),
  TT && emp 
|--
  “ (0 <= bn) ”
  &&  emp
).

Definition mpz_abs_sub_entail_wit_4_r_eq_a_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (an >= INT_MIN)) (PreH2 : (1 <= an)) (PreH3 : (an <= INT_MAX)) (PreH4 : (bcap <= INT_MAX)) (PreH5 : (bsize <= INT_MAX)) (PreH6 : (rsize <= INT_MAX)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (cmp <= INT_MAX)) (PreH9 : (bcap >= INT_MIN)) (PreH10 : (bsize >= INT_MIN)) (PreH11 : (rcap >= INT_MIN)) (PreH12 : (rsize >= INT_MIN)) (PreH13 : (bn >= INT_MIN)) (PreH14 : (cmp >= INT_MIN)) (PreH15 : (cmp > 0)) (PreH16 : ((Zabs (za)) > (Zabs (zb)))) (PreH17 : (cmp = 1)) (PreH18 : (an = (Zabs (rsize)))) (PreH19 : (bn = (Zabs (bsize)))) (PreH20 : (same_sign za rsize )) (PreH21 : (same_sign zb bsize )) (PreH22 : ((Zabs (rsize)) <= rcap)) (PreH23 : (0 <= rcap)) (PreH24 : (rcap <= INT_MAX)) (PreH25 : ((Zabs (bsize)) <= bcap)) (PreH26 : (r = a)),
  (0 <= bn)
.

Definition mpz_abs_sub_entail_wit_5_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (0 <= bn)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (an >= INT_MIN)) (PreH4 : (1 <= an)) (PreH5 : (an <= INT_MAX)) (PreH6 : (bcap <= INT_MAX)) (PreH7 : (bsize <= INT_MAX)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (bn <= INT_MAX)) (PreH10 : (cmp <= INT_MAX)) (PreH11 : (bcap >= INT_MIN)) (PreH12 : (bsize >= INT_MIN)) (PreH13 : (rcap >= INT_MIN)) (PreH14 : (rsize >= INT_MIN)) (PreH15 : (bn >= INT_MIN)) (PreH16 : (cmp >= INT_MIN)) (PreH17 : (cmp > 0)) (PreH18 : ((Zabs (za)) > (Zabs (zb)))) (PreH19 : (cmp = 1)) (PreH20 : (an = (Zabs (rsize)))) (PreH21 : (bn = (Zabs (bsize)))) (PreH22 : (same_sign za rsize )) (PreH23 : (same_sign zb bsize )) (PreH24 : ((Zabs (rsize)) <= rcap)) (PreH25 : (0 <= rcap)) (PreH26 : (rcap <= INT_MAX)) (PreH27 : ((Zabs (bsize)) <= bcap)) (PreH28 : (r = a)),
  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (0 <= bn) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (1 <= an) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (cmp <= INT_MAX) ”
  &&  “ (bcap >= INT_MIN) ”
  &&  “ (bsize >= INT_MIN) ”
  &&  “ (rcap >= INT_MIN) ”
  &&  “ (rsize >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (cmp >= INT_MIN) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (za)) > (Zabs (zb))) ”
  &&  “ (cmp = 1) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
.

Definition mpz_abs_sub_entail_wit_6_non_alias :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (retval_3 = 1)) (PreH4 : (retval_2 = (Zabs (size_2)))) (PreH5 : (same_sign m size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (retval = (Zabs (size)))) (PreH8 : (same_sign n size )) (PreH9 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  EX (rptr: Z)  (rsize: Z)  (rcap: Z)  (b__mp_size: Z)  (b__mp_alloc: Z)  (a__mp_size: Z)  (a__mp_alloc: Z)  (a__mp_d: Z)  (b__mp_d: Z) ,
  “ (retval_3 > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (retval_2 = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (retval = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) retval )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) retval_2 )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval_3 > 0)) (PreH4 : ((Zabs (n)) > (Zabs (m)))) (PreH5 : (retval_3 = 1)) (PreH6 : (retval_2 = (Zabs (size_2)))) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (retval = (Zabs (size)))) (PreH10 : (same_sign n size )) (PreH11 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (cap_3 >= 0) ”
  &&  emp
).

Definition mpz_abs_sub_entail_wit_6_non_alias_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval_3 > 0)) (PreH4 : ((Zabs (n)) > (Zabs (m)))) (PreH5 : (retval_3 = 1)) (PreH6 : (retval_2 = (Zabs (size_2)))) (PreH7 : (same_sign m size_2 )) (PreH8 : ((Zabs (size_2)) <= cap_2)) (PreH9 : (retval = (Zabs (size)))) (PreH10 : (same_sign n size )) (PreH11 : ((Zabs (size)) <= cap)),
  (cap_3 >= 0)
.

Definition mpz_abs_sub_entail_wit_7_non_alias :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max (an) (rcap)))) (PreH3 : (cmp > 0)) (PreH4 : ((Zabs (n)) > (Zabs (m)))) (PreH5 : (cmp = 1)) (PreH6 : (bn = (Zabs (b__mp_size)))) (PreH7 : (same_sign m b__mp_size )) (PreH8 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH9 : (an = (Zabs (a__mp_size)))) (PreH10 : (same_sign n a__mp_size )) (PreH11 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (same_sign l rsize )) (PreH14 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (an) (rcap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
|--
  EX (rsize_2: Z)  (rcap_2: Z)  (b__mp_size_2: Z)  (b__mp_alloc_2: Z)  (a__mp_size_2: Z)  (a__mp_alloc_2: Z)  (r__mp_alloc: Z)  (r__mp_d: Z)  (a__mp_d_2: Z)  (b__mp_d_2: Z) ,
  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size_2))) ”
  &&  “ (same_sign m b__mp_size_2 ) ”
  &&  “ ((Zabs (b__mp_size_2)) <= b__mp_alloc_2) ”
  &&  “ (an = (Zabs (a__mp_size_2))) ”
  &&  “ (same_sign n a__mp_size_2 ) ”
  &&  “ ((Zabs (a__mp_size_2)) <= a__mp_alloc_2) ”
  &&  “ (same_sign l rsize_2 ) ”
  &&  “ ((Zabs (rsize_2)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap_2))) ”
  &&  “ (r__mp_d = retval) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize_2)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2))) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d_2)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d_2 (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d_2)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d_2 (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d_2 (Zabs (b__mp_size_2)) b__mp_alloc_2 )
  **  (UIntArray.undef_seg a__mp_d_2 (Zabs (a__mp_size_2)) a__mp_alloc_2 )
  **  (UIntArray.undef_full retval an )
  **  (UIntArray.undef_seg retval an (Z.max ((Z.max (an) (1))) (rcap_2)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max (an) (rcap)))) (PreH3 : (cmp > 0)) (PreH4 : ((Zabs (n)) > (Zabs (m)))) (PreH5 : (cmp = 1)) (PreH6 : (bn = (Zabs (b__mp_size)))) (PreH7 : (same_sign m b__mp_size )) (PreH8 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH9 : (an = (Zabs (a__mp_size)))) (PreH10 : (same_sign n a__mp_size )) (PreH11 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (same_sign l rsize )) (PreH14 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (an) (rcap)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
|--
  EX (rcap_2: Z) ,
  “ (z__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap_2))) ”
  &&  “ (z__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap_2))) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap_2))) ”
  &&  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_full retval an )
  **  (UIntArray.undef_seg retval an (Z.max ((Z.max (an) (1))) (rcap_2)) )
).

Definition mpz_abs_sub_entail_wit_8_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign za rsize )) (PreH2 : (z__mp_alloc = (Z.max (an) (rcap)))) (PreH3 : (0 <= rcap)) (PreH4 : (rcap <= INT_MAX)) (PreH5 : (0 <= bn)) (PreH6 : (bn <= INT_MAX)) (PreH7 : (an >= INT_MIN)) (PreH8 : (1 <= an)) (PreH9 : (an <= INT_MAX)) (PreH10 : (bcap <= INT_MAX)) (PreH11 : (bsize <= INT_MAX)) (PreH12 : (rsize <= INT_MAX)) (PreH13 : (bn <= INT_MAX)) (PreH14 : (cmp <= INT_MAX)) (PreH15 : (bcap >= INT_MIN)) (PreH16 : (bsize >= INT_MIN)) (PreH17 : (rcap >= INT_MIN)) (PreH18 : (rsize >= INT_MIN)) (PreH19 : (bn >= INT_MIN)) (PreH20 : (cmp >= INT_MIN)) (PreH21 : (cmp > 0)) (PreH22 : ((Zabs (za)) > (Zabs (zb)))) (PreH23 : (cmp = 1)) (PreH24 : (an = (Zabs (rsize)))) (PreH25 : (bn = (Zabs (bsize)))) (PreH26 : (same_sign za rsize )) (PreH27 : (same_sign zb bsize )) (PreH28 : ((Zabs (rsize)) <= rcap)) (PreH29 : (0 <= rcap)) (PreH30 : (rcap <= INT_MAX)) (PreH31 : ((Zabs (bsize)) <= bcap)) (PreH32 : (r = a)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (an) (rcap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  EX (rcap_new: Z) ,
  “ (cmp > 0) ”
  &&  “ ((Zabs (za)) > (Zabs (zb))) ”
  &&  “ (cmp = 1) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_new) ”
  &&  “ (0 <= rcap_new) ”
  &&  “ (rcap_new <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (an <= rcap_new) ”
  &&  “ (a = r) ”
  &&  “ (r = a) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD retval (Zabs (za)) an )
  **  (UIntArray.undef_seg retval an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc <= INT_MAX)) (PreH2 : (z__mp_alloc >= INT_MIN)) (PreH3 : (same_sign za rsize )) (PreH4 : (z__mp_alloc = (Z.max (an) (rcap)))) (PreH5 : (0 <= rcap)) (PreH6 : (rcap <= INT_MAX)) (PreH7 : (0 <= bn)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (an >= INT_MIN)) (PreH10 : (1 <= an)) (PreH11 : (an <= INT_MAX)) (PreH12 : (bcap <= INT_MAX)) (PreH13 : (bsize <= INT_MAX)) (PreH14 : (rsize <= INT_MAX)) (PreH15 : (bn <= INT_MAX)) (PreH16 : (cmp <= INT_MAX)) (PreH17 : (bcap >= INT_MIN)) (PreH18 : (bsize >= INT_MIN)) (PreH19 : (rcap >= INT_MIN)) (PreH20 : (rsize >= INT_MIN)) (PreH21 : (bn >= INT_MIN)) (PreH22 : (cmp >= INT_MIN)) (PreH23 : (cmp > 0)) (PreH24 : ((Zabs (za)) > (Zabs (zb)))) (PreH25 : (cmp = 1)) (PreH26 : (an = (Zabs (rsize)))) (PreH27 : (bn = (Zabs (bsize)))) (PreH28 : (same_sign za rsize )) (PreH29 : (same_sign zb bsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (0 <= rcap)) (PreH32 : (rcap <= INT_MAX)) (PreH33 : ((Zabs (bsize)) <= bcap)) (PreH34 : (r = a)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (an) (rcap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
|--
  EX (rcap_new: Z) ,
  “ (cmp > 0) ”
  &&  “ ((Zabs (za)) > (Zabs (zb))) ”
  &&  “ (cmp = 1) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_new) ”
  &&  “ (0 <= rcap_new) ”
  &&  “ (rcap_new <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (an <= rcap_new) ”
  &&  “ (a = r) ”
  &&  “ (r = a) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD retval (Zabs (za)) an )
  **  (UIntArray.undef_seg retval an rcap_new )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
).

Definition mpz_abs_sub_entail_wit_9_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (za)) < (Zabs (zb)))) (PreH4 : (retval_3 = (-1))) (PreH5 : (retval_2 = (Zabs (bsize)))) (PreH6 : (retval = (Zabs (rsize)))) (PreH7 : (r = a)) (PreH8 : (INT_MIN < rsize)) (PreH9 : (rsize <= INT_MAX)) (PreH10 : (INT_MIN < bsize)) (PreH11 : (bsize <= INT_MAX)) (PreH12 : (0 <= rcap)) (PreH13 : (rcap <= INT_MAX)) (PreH14 : (0 <= bcap)) (PreH15 : (bcap <= INT_MAX)) (PreH16 : ((Zabs (rsize)) <= rcap)) (PreH17 : (same_sign za rsize )) (PreH18 : ((Zabs (bsize)) <= bcap)) (PreH19 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (retval_3 < 0) ”
  &&  “ ((Zabs (za)) < (Zabs (zb))) ”
  &&  “ (retval_3 = (-1)) ”
  &&  “ (retval = (Zabs (rsize))) ”
  &&  “ (retval_2 = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  (UIntArray.undef_seg bptr retval_2 bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (rcap >= INT_MIN)) (PreH2 : (rsize >= INT_MIN)) (PreH3 : (retval_3 < 0)) (PreH4 : (retval_3 <= 0)) (PreH5 : ((Zabs (za)) < (Zabs (zb)))) (PreH6 : (retval_3 = (-1))) (PreH7 : (retval_2 = (Zabs (bsize)))) (PreH8 : (retval = (Zabs (rsize)))) (PreH9 : (r = a)) (PreH10 : (INT_MIN < rsize)) (PreH11 : (rsize <= INT_MAX)) (PreH12 : (INT_MIN < bsize)) (PreH13 : (bsize <= INT_MAX)) (PreH14 : (0 <= rcap)) (PreH15 : (rcap <= INT_MAX)) (PreH16 : (0 <= bcap)) (PreH17 : (bcap <= INT_MAX)) (PreH18 : ((Zabs (rsize)) <= rcap)) (PreH19 : (same_sign za rsize )) (PreH20 : ((Zabs (bsize)) <= bcap)) (PreH21 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
|--
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
).

Definition mpz_abs_sub_entail_wit_9_r_eq_a_split_goal_spatial :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (rcap >= INT_MIN)) (PreH2 : (rsize >= INT_MIN)) (PreH3 : (retval_3 < 0)) (PreH4 : (retval_3 <= 0)) (PreH5 : ((Zabs (za)) < (Zabs (zb)))) (PreH6 : (retval_3 = (-1))) (PreH7 : (retval_2 = (Zabs (bsize)))) (PreH8 : (retval = (Zabs (rsize)))) (PreH9 : (r = a)) (PreH10 : (INT_MIN < rsize)) (PreH11 : (rsize <= INT_MAX)) (PreH12 : (INT_MIN < bsize)) (PreH13 : (bsize <= INT_MAX)) (PreH14 : (0 <= rcap)) (PreH15 : (rcap <= INT_MAX)) (PreH16 : (0 <= bcap)) (PreH17 : (bcap <= INT_MAX)) (PreH18 : ((Zabs (rsize)) <= rcap)) (PreH19 : (same_sign za rsize )) (PreH20 : ((Zabs (bsize)) <= bcap)) (PreH21 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
|--
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
.

Definition mpz_abs_sub_entail_wit_10_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (cmp < 0)) (PreH2 : ((Zabs (za)) < (Zabs (zb)))) (PreH3 : (cmp = (-1))) (PreH4 : (an = (Zabs (rsize)))) (PreH5 : (bn = (Zabs (bsize)))) (PreH6 : (same_sign za rsize )) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (rsize)) <= rcap)) (PreH9 : (0 <= rcap)) (PreH10 : (rcap <= INT_MAX)) (PreH11 : ((Zabs (bsize)) <= bcap)) (PreH12 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (1 <= bn) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (cmp <= INT_MAX) ”
  &&  “ (bcap >= INT_MIN) ”
  &&  “ (bsize >= INT_MIN) ”
  &&  “ (rcap >= INT_MIN) ”
  &&  “ (rsize >= INT_MIN) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (cmp >= INT_MIN) ”
  &&  “ (cmp < 0) ”
  &&  “ ((Zabs (za)) < (Zabs (zb))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp < 0)) (PreH15 : ((Zabs (za)) < (Zabs (zb)))) (PreH16 : (cmp = (-1))) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (0 <= rcap)) (PreH23 : (rcap <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (r = a)),
  TT && emp 
|--
  “ (1 <= bn) ”
  &&  emp
).

Definition mpz_abs_sub_entail_wit_10_r_eq_a_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp < 0)) (PreH15 : ((Zabs (za)) < (Zabs (zb)))) (PreH16 : (cmp = (-1))) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (0 <= rcap)) (PreH23 : (rcap <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (r = a)),
  (1 <= bn)
.

Definition mpz_abs_sub_entail_wit_11_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (1 <= bn)) (PreH2 : (bn <= INT_MAX)) (PreH3 : (bcap <= INT_MAX)) (PreH4 : (bsize <= INT_MAX)) (PreH5 : (rsize <= INT_MAX)) (PreH6 : (an <= INT_MAX)) (PreH7 : (cmp <= INT_MAX)) (PreH8 : (bcap >= INT_MIN)) (PreH9 : (bsize >= INT_MIN)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp < 0)) (PreH15 : ((Zabs (za)) < (Zabs (zb)))) (PreH16 : (cmp = (-1))) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (0 <= rcap)) (PreH23 : (rcap <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (r = a)),
  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= an) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (1 <= bn) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (cmp <= INT_MAX) ”
  &&  “ (bcap >= INT_MIN) ”
  &&  “ (bsize >= INT_MIN) ”
  &&  “ (rcap >= INT_MIN) ”
  &&  “ (rsize >= INT_MIN) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (cmp >= INT_MIN) ”
  &&  “ (cmp < 0) ”
  &&  “ ((Zabs (za)) < (Zabs (zb))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (bn >= INT_MIN)) (PreH2 : (1 <= bn)) (PreH3 : (bn <= INT_MAX)) (PreH4 : (bcap <= INT_MAX)) (PreH5 : (bsize <= INT_MAX)) (PreH6 : (rsize <= INT_MAX)) (PreH7 : (an <= INT_MAX)) (PreH8 : (cmp <= INT_MAX)) (PreH9 : (bcap >= INT_MIN)) (PreH10 : (bsize >= INT_MIN)) (PreH11 : (rcap >= INT_MIN)) (PreH12 : (rsize >= INT_MIN)) (PreH13 : (an >= INT_MIN)) (PreH14 : (cmp >= INT_MIN)) (PreH15 : (cmp < 0)) (PreH16 : ((Zabs (za)) < (Zabs (zb)))) (PreH17 : (cmp = (-1))) (PreH18 : (an = (Zabs (rsize)))) (PreH19 : (bn = (Zabs (bsize)))) (PreH20 : (same_sign za rsize )) (PreH21 : (same_sign zb bsize )) (PreH22 : ((Zabs (rsize)) <= rcap)) (PreH23 : (0 <= rcap)) (PreH24 : (rcap <= INT_MAX)) (PreH25 : ((Zabs (bsize)) <= bcap)) (PreH26 : (r = a)),
  TT && emp 
|--
  “ (0 <= an) ”
  &&  emp
).

Definition mpz_abs_sub_entail_wit_11_r_eq_a_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (bn >= INT_MIN)) (PreH2 : (1 <= bn)) (PreH3 : (bn <= INT_MAX)) (PreH4 : (bcap <= INT_MAX)) (PreH5 : (bsize <= INT_MAX)) (PreH6 : (rsize <= INT_MAX)) (PreH7 : (an <= INT_MAX)) (PreH8 : (cmp <= INT_MAX)) (PreH9 : (bcap >= INT_MIN)) (PreH10 : (bsize >= INT_MIN)) (PreH11 : (rcap >= INT_MIN)) (PreH12 : (rsize >= INT_MIN)) (PreH13 : (an >= INT_MIN)) (PreH14 : (cmp >= INT_MIN)) (PreH15 : (cmp < 0)) (PreH16 : ((Zabs (za)) < (Zabs (zb)))) (PreH17 : (cmp = (-1))) (PreH18 : (an = (Zabs (rsize)))) (PreH19 : (bn = (Zabs (bsize)))) (PreH20 : (same_sign za rsize )) (PreH21 : (same_sign zb bsize )) (PreH22 : ((Zabs (rsize)) <= rcap)) (PreH23 : (0 <= rcap)) (PreH24 : (rcap <= INT_MAX)) (PreH25 : ((Zabs (bsize)) <= bcap)) (PreH26 : (r = a)),
  (0 <= an)
.

Definition mpz_abs_sub_entail_wit_12_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (0 <= an)) (PreH2 : (an <= INT_MAX)) (PreH3 : (bn >= INT_MIN)) (PreH4 : (1 <= bn)) (PreH5 : (bn <= INT_MAX)) (PreH6 : (bcap <= INT_MAX)) (PreH7 : (bsize <= INT_MAX)) (PreH8 : (rsize <= INT_MAX)) (PreH9 : (an <= INT_MAX)) (PreH10 : (cmp <= INT_MAX)) (PreH11 : (bcap >= INT_MIN)) (PreH12 : (bsize >= INT_MIN)) (PreH13 : (rcap >= INT_MIN)) (PreH14 : (rsize >= INT_MIN)) (PreH15 : (an >= INT_MIN)) (PreH16 : (cmp >= INT_MIN)) (PreH17 : (cmp < 0)) (PreH18 : ((Zabs (za)) < (Zabs (zb)))) (PreH19 : (cmp = (-1))) (PreH20 : (an = (Zabs (rsize)))) (PreH21 : (bn = (Zabs (bsize)))) (PreH22 : (same_sign za rsize )) (PreH23 : (same_sign zb bsize )) (PreH24 : ((Zabs (rsize)) <= rcap)) (PreH25 : (0 <= rcap)) (PreH26 : (rcap <= INT_MAX)) (PreH27 : ((Zabs (bsize)) <= bcap)) (PreH28 : (r = a)),
  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (0 <= an) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (1 <= bn) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (cmp <= INT_MAX) ”
  &&  “ (bcap >= INT_MIN) ”
  &&  “ (bsize >= INT_MIN) ”
  &&  “ (rcap >= INT_MIN) ”
  &&  “ (rsize >= INT_MIN) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (cmp >= INT_MIN) ”
  &&  “ (cmp < 0) ”
  &&  “ ((Zabs (za)) < (Zabs (zb))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
.

Definition mpz_abs_sub_entail_wit_13_non_alias :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 < 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (retval_3 = (-1))) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  EX (rptr: Z)  (rsize: Z)  (rcap: Z)  (b__mp_size: Z)  (b__mp_alloc: Z)  (a__mp_size: Z)  (a__mp_alloc: Z)  (a__mp_d: Z)  (b__mp_d: Z) ,
  “ (retval_3 < 0) ”
  &&  “ (retval_3 <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (retval_3 = (-1)) ”
  &&  “ (retval_2 = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (retval = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) retval )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) retval_2 )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval_3 < 0)) (PreH4 : (retval_3 <= 0)) (PreH5 : ((Zabs (n)) < (Zabs (m)))) (PreH6 : (retval_3 = (-1))) (PreH7 : (retval_2 = (Zabs (size_2)))) (PreH8 : (same_sign m size_2 )) (PreH9 : ((Zabs (size_2)) <= cap_2)) (PreH10 : (retval = (Zabs (size)))) (PreH11 : (same_sign n size )) (PreH12 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (cap_3 >= 0) ”
  &&  emp
).

Definition mpz_abs_sub_entail_wit_13_non_alias_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign l size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (retval_3 < 0)) (PreH4 : (retval_3 <= 0)) (PreH5 : ((Zabs (n)) < (Zabs (m)))) (PreH6 : (retval_3 = (-1))) (PreH7 : (retval_2 = (Zabs (size_2)))) (PreH8 : (same_sign m size_2 )) (PreH9 : ((Zabs (size_2)) <= cap_2)) (PreH10 : (retval = (Zabs (size)))) (PreH11 : (same_sign n size )) (PreH12 : ((Zabs (size)) <= cap)),
  (cap_3 >= 0)
.

Definition mpz_abs_sub_entail_wit_14_non_alias :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max (bn) (rcap)))) (PreH3 : (cmp < 0)) (PreH4 : (cmp <= 0)) (PreH5 : ((Zabs (n)) < (Zabs (m)))) (PreH6 : (cmp = (-1))) (PreH7 : (bn = (Zabs (b__mp_size)))) (PreH8 : (same_sign m b__mp_size )) (PreH9 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH10 : (an = (Zabs (a__mp_size)))) (PreH11 : (same_sign n a__mp_size )) (PreH12 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH13 : ((Zabs (rsize)) <= rcap)) (PreH14 : (same_sign l rsize )) (PreH15 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (bn) (rcap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
|--
  EX (rsize_2: Z)  (rcap_2: Z)  (b__mp_size_2: Z)  (b__mp_alloc_2: Z)  (a__mp_size_2: Z)  (a__mp_alloc_2: Z)  (r__mp_alloc: Z)  (r__mp_d: Z)  (a__mp_d_2: Z)  (b__mp_d_2: Z) ,
  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size_2))) ”
  &&  “ (same_sign m b__mp_size_2 ) ”
  &&  “ ((Zabs (b__mp_size_2)) <= b__mp_alloc_2) ”
  &&  “ (an = (Zabs (a__mp_size_2))) ”
  &&  “ (same_sign n a__mp_size_2 ) ”
  &&  “ ((Zabs (a__mp_size_2)) <= a__mp_alloc_2) ”
  &&  “ (same_sign l rsize_2 ) ”
  &&  “ ((Zabs (rsize_2)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap_2))) ”
  &&  “ (r__mp_d = retval) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize_2)) ) ”
  &&  “ (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap_2))) ”
  &&  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d_2)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d_2 (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d_2)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d_2 (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d_2 (Zabs (b__mp_size_2)) b__mp_alloc_2 )
  **  (UIntArray.undef_seg a__mp_d_2 (Zabs (a__mp_size_2)) a__mp_alloc_2 )
  **  (UIntArray.undef_full retval bn )
  **  (UIntArray.undef_seg retval bn (Z.max ((Z.max (bn) (1))) (rcap_2)) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign l rsize )) (PreH2 : (z__mp_alloc = (Z.max (bn) (rcap)))) (PreH3 : (cmp < 0)) (PreH4 : (cmp <= 0)) (PreH5 : ((Zabs (n)) < (Zabs (m)))) (PreH6 : (cmp = (-1))) (PreH7 : (bn = (Zabs (b__mp_size)))) (PreH8 : (same_sign m b__mp_size )) (PreH9 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH10 : (an = (Zabs (a__mp_size)))) (PreH11 : (same_sign n a__mp_size )) (PreH12 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH13 : ((Zabs (rsize)) <= rcap)) (PreH14 : (same_sign l rsize )) (PreH15 : (rcap >= 0)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (bn) (rcap)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
|--
  EX (rcap_2: Z) ,
  “ (z__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap_2))) ”
  &&  “ (z__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap_2))) ”
  &&  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap_2))) ”
  &&  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_full retval bn )
  **  (UIntArray.undef_seg retval bn (Z.max ((Z.max (bn) (1))) (rcap_2)) )
).

Definition mpz_abs_sub_entail_wit_15_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign za rsize )) (PreH2 : (z__mp_alloc = (Z.max (bn) (rcap)))) (PreH3 : (0 <= rcap)) (PreH4 : (rcap <= INT_MAX)) (PreH5 : (0 <= an)) (PreH6 : (an <= INT_MAX)) (PreH7 : (bn >= INT_MIN)) (PreH8 : (1 <= bn)) (PreH9 : (bn <= INT_MAX)) (PreH10 : (bcap <= INT_MAX)) (PreH11 : (bsize <= INT_MAX)) (PreH12 : (rsize <= INT_MAX)) (PreH13 : (an <= INT_MAX)) (PreH14 : (cmp <= INT_MAX)) (PreH15 : (bcap >= INT_MIN)) (PreH16 : (bsize >= INT_MIN)) (PreH17 : (rcap >= INT_MIN)) (PreH18 : (rsize >= INT_MIN)) (PreH19 : (an >= INT_MIN)) (PreH20 : (cmp >= INT_MIN)) (PreH21 : (cmp < 0)) (PreH22 : ((Zabs (za)) < (Zabs (zb)))) (PreH23 : (cmp = (-1))) (PreH24 : (an = (Zabs (rsize)))) (PreH25 : (bn = (Zabs (bsize)))) (PreH26 : (same_sign za rsize )) (PreH27 : (same_sign zb bsize )) (PreH28 : ((Zabs (rsize)) <= rcap)) (PreH29 : (0 <= rcap)) (PreH30 : (rcap <= INT_MAX)) (PreH31 : ((Zabs (bsize)) <= bcap)) (PreH32 : (r = a)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (bn) (rcap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  EX (rcap_new: Z) ,
  “ (cmp < 0) ”
  &&  “ ((Zabs (za)) < (Zabs (zb))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_new) ”
  &&  “ (0 <= rcap_new) ”
  &&  “ (rcap_new <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (bn <= rcap_new) ”
  &&  “ (a = r) ”
  &&  “ (r = a) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD retval (Zabs (za)) an )
  **  (UIntArray.undef_seg retval an bn )
  **  (UIntArray.undef_seg retval bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc <= INT_MAX)) (PreH2 : (z__mp_alloc >= INT_MIN)) (PreH3 : (same_sign za rsize )) (PreH4 : (z__mp_alloc = (Z.max (bn) (rcap)))) (PreH5 : (0 <= rcap)) (PreH6 : (rcap <= INT_MAX)) (PreH7 : (0 <= an)) (PreH8 : (an <= INT_MAX)) (PreH9 : (bn >= INT_MIN)) (PreH10 : (1 <= bn)) (PreH11 : (bn <= INT_MAX)) (PreH12 : (bcap <= INT_MAX)) (PreH13 : (bsize <= INT_MAX)) (PreH14 : (rsize <= INT_MAX)) (PreH15 : (an <= INT_MAX)) (PreH16 : (cmp <= INT_MAX)) (PreH17 : (bcap >= INT_MIN)) (PreH18 : (bsize >= INT_MIN)) (PreH19 : (rcap >= INT_MIN)) (PreH20 : (rsize >= INT_MIN)) (PreH21 : (an >= INT_MIN)) (PreH22 : (cmp >= INT_MIN)) (PreH23 : (cmp < 0)) (PreH24 : ((Zabs (za)) < (Zabs (zb)))) (PreH25 : (cmp = (-1))) (PreH26 : (an = (Zabs (rsize)))) (PreH27 : (bn = (Zabs (bsize)))) (PreH28 : (same_sign za rsize )) (PreH29 : (same_sign zb bsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (0 <= rcap)) (PreH32 : (rcap <= INT_MAX)) (PreH33 : ((Zabs (bsize)) <= bcap)) (PreH34 : (r = a)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (bn) (rcap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
|--
  EX (rcap_new: Z) ,
  “ (cmp < 0) ”
  &&  “ ((Zabs (za)) < (Zabs (zb))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_new) ”
  &&  “ (0 <= rcap_new) ”
  &&  “ (rcap_new <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (bn <= rcap_new) ”
  &&  “ (a = r) ”
  &&  “ (r = a) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD retval (Zabs (za)) an )
  **  (UIntArray.undef_seg retval an bn )
  **  (UIntArray.undef_seg retval bn rcap_new )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
).

Definition mpz_abs_sub_return_wit_1_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (za)) = (Zabs (zb)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (bsize)))) (PreH6 : (retval = (Zabs (rsize)))) (PreH7 : (r = a)) (PreH8 : (INT_MIN < rsize)) (PreH9 : (rsize <= INT_MAX)) (PreH10 : (INT_MIN < bsize)) (PreH11 : (bsize <= INT_MAX)) (PreH12 : (0 <= rcap)) (PreH13 : (rcap <= INT_MAX)) (PreH14 : (0 <= bcap)) (PreH15 : (bcap <= INT_MAX)) (PreH16 : ((Zabs (rsize)) <= rcap)) (PreH17 : (same_sign za rsize )) (PreH18 : ((Zabs (bsize)) <= bcap)) (PreH19 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) 0 )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (rcap >= INT_MIN)) (PreH2 : (rsize >= INT_MIN)) (PreH3 : (retval_3 >= 0)) (PreH4 : (retval_3 <= 0)) (PreH5 : ((Zabs (za)) = (Zabs (zb)))) (PreH6 : (retval_3 = 0)) (PreH7 : (retval_2 = (Zabs (bsize)))) (PreH8 : (retval = (Zabs (rsize)))) (PreH9 : (r = a)) (PreH10 : (INT_MIN < rsize)) (PreH11 : (rsize <= INT_MAX)) (PreH12 : (INT_MIN < bsize)) (PreH13 : (bsize <= INT_MAX)) (PreH14 : (0 <= rcap)) (PreH15 : (rcap <= INT_MAX)) (PreH16 : (0 <= bcap)) (PreH17 : (bcap <= INT_MAX)) (PreH18 : ((Zabs (rsize)) <= rcap)) (PreH19 : (same_sign za rsize )) (PreH20 : ((Zabs (bsize)) <= bcap)) (PreH21 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
|--
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) 0 )
).

Definition mpz_abs_sub_return_wit_1_r_eq_a_split_goal_spatial :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (rcap >= INT_MIN)) (PreH2 : (rsize >= INT_MIN)) (PreH3 : (retval_3 >= 0)) (PreH4 : (retval_3 <= 0)) (PreH5 : ((Zabs (za)) = (Zabs (zb)))) (PreH6 : (retval_3 = 0)) (PreH7 : (retval_2 = (Zabs (bsize)))) (PreH8 : (retval = (Zabs (rsize)))) (PreH9 : (r = a)) (PreH10 : (INT_MIN < rsize)) (PreH11 : (rsize <= INT_MAX)) (PreH12 : (INT_MIN < bsize)) (PreH13 : (bsize <= INT_MAX)) (PreH14 : (0 <= rcap)) (PreH15 : (rcap <= INT_MAX)) (PreH16 : (0 <= bcap)) (PreH17 : (bcap <= INT_MAX)) (PreH18 : ((Zabs (rsize)) <= rcap)) (PreH19 : (same_sign za rsize )) (PreH20 : ((Zabs (bsize)) <= bcap)) (PreH21 : (same_sign zb bsize )),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
|--
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) 0 )
.

Definition mpz_abs_sub_return_wit_2_non_alias :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) 0 )
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  (store_Z r l )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) 0 )
).

Definition mpz_abs_sub_return_wit_2_non_alias_split_goal_spatial :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 >= 0)) (PreH2 : (retval_3 <= 0)) (PreH3 : ((Zabs (n)) = (Zabs (m)))) (PreH4 : (retval_3 = 0)) (PreH5 : (retval_2 = (Zabs (size_2)))) (PreH6 : (same_sign m size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (retval = (Zabs (size)))) (PreH9 : (same_sign n size )) (PreH10 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  (store_Z r l )
|--
  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) 0 )
.

Definition mpz_abs_sub_return_wit_3_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= bn)) (PreH3 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (zb)) - (Zabs (za)) ))) (PreH4 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH5 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH6 : (cmp < 0)) (PreH7 : ((Zabs (za)) < (Zabs (zb)))) (PreH8 : (cmp = (-1))) (PreH9 : (an = (Zabs (rsize)))) (PreH10 : (bn = (Zabs (bsize)))) (PreH11 : (same_sign za rsize )) (PreH12 : (same_sign zb bsize )) (PreH13 : ((Zabs (rsize)) <= rcap_new)) (PreH14 : (0 <= rcap_new)) (PreH15 : (rcap_new <= INT_MAX)) (PreH16 : ((Zabs (bsize)) <= bcap)) (PreH17 : (bn <= rcap_new)) (PreH18 : (a_2 = r)) (PreH19 : (r = a)),
  (mpd_store_Z_compact UINT_MOD rptr_new val_r_out retval_2 )
  **  (UIntArray.undef_seg rptr_new retval_2 bn )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) (-retval_2) )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (rsize <= INT_MAX)) (PreH2 : (rcap_new >= INT_MIN)) (PreH3 : (rsize >= INT_MIN)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= bn)) (PreH6 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (zb)) - (Zabs (za)) ))) (PreH7 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH8 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH9 : (cmp < 0)) (PreH10 : ((Zabs (za)) < (Zabs (zb)))) (PreH11 : (cmp = (-1))) (PreH12 : (an = (Zabs (rsize)))) (PreH13 : (bn = (Zabs (bsize)))) (PreH14 : (same_sign za rsize )) (PreH15 : (same_sign zb bsize )) (PreH16 : ((Zabs (rsize)) <= rcap_new)) (PreH17 : (0 <= rcap_new)) (PreH18 : (rcap_new <= INT_MAX)) (PreH19 : ((Zabs (bsize)) <= bcap)) (PreH20 : (bn <= rcap_new)) (PreH21 : (a_2 = r)) (PreH22 : (r = a)),
  (mpd_store_Z_compact UINT_MOD rptr_new val_r_out retval_2 )
  **  (UIntArray.undef_seg rptr_new retval_2 bn )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
|--
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) (-retval_2) )
).

Definition mpz_abs_sub_return_wit_3_r_eq_a_split_goal_spatial :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (rsize <= INT_MAX)) (PreH2 : (rcap_new >= INT_MIN)) (PreH3 : (rsize >= INT_MIN)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= bn)) (PreH6 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (zb)) - (Zabs (za)) ))) (PreH7 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH8 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH9 : (cmp < 0)) (PreH10 : ((Zabs (za)) < (Zabs (zb)))) (PreH11 : (cmp = (-1))) (PreH12 : (an = (Zabs (rsize)))) (PreH13 : (bn = (Zabs (bsize)))) (PreH14 : (same_sign za rsize )) (PreH15 : (same_sign zb bsize )) (PreH16 : ((Zabs (rsize)) <= rcap_new)) (PreH17 : (0 <= rcap_new)) (PreH18 : (rcap_new <= INT_MAX)) (PreH19 : ((Zabs (bsize)) <= bcap)) (PreH20 : (bn <= rcap_new)) (PreH21 : (a_2 = r)) (PreH22 : (r = a)),
  (mpd_store_Z_compact UINT_MOD rptr_new val_r_out retval_2 )
  **  (UIntArray.undef_seg rptr_new retval_2 bn )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
|--
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) (-retval_2) )
.

Definition mpz_abs_sub_return_wit_4_non_alias :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= bn)) (PreH3 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH4 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH5 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH6 : (cmp < 0)) (PreH7 : (cmp <= 0)) (PreH8 : ((Zabs (n)) < (Zabs (m)))) (PreH9 : (cmp = (-1))) (PreH10 : (bn = (Zabs (b__mp_size)))) (PreH11 : (same_sign m b__mp_size )) (PreH12 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH13 : (an = (Zabs (a__mp_size)))) (PreH14 : (same_sign n a__mp_size )) (PreH15 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH16 : (same_sign l rsize )) (PreH17 : ((Zabs (rsize)) <= rcap)) (PreH18 : (rcap >= 0)) (PreH19 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH20 : (r__mp_d = rp)) (PreH21 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH22 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) (-retval_2) )
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (r__mp_alloc >= INT_MIN)) (PreH4 : (rsize >= INT_MIN)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= bn)) (PreH7 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH8 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH9 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH10 : (cmp < 0)) (PreH11 : (cmp <= 0)) (PreH12 : ((Zabs (n)) < (Zabs (m)))) (PreH13 : (cmp = (-1))) (PreH14 : (bn = (Zabs (b__mp_size)))) (PreH15 : (same_sign m b__mp_size )) (PreH16 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH17 : (an = (Zabs (a__mp_size)))) (PreH18 : (same_sign n a__mp_size )) (PreH19 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH20 : (same_sign l rsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (rcap >= 0)) (PreH23 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH24 : (r__mp_d = rp)) (PreH25 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH26 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) (Zabs (b__mp_size)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) (Zabs (a__mp_size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) (-retval_2) )
).

Definition mpz_abs_sub_return_wit_4_non_alias_split_goal_spatial :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (r__mp_alloc >= INT_MIN)) (PreH4 : (rsize >= INT_MIN)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= bn)) (PreH7 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH8 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH9 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH10 : (cmp < 0)) (PreH11 : (cmp <= 0)) (PreH12 : ((Zabs (n)) < (Zabs (m)))) (PreH13 : (cmp = (-1))) (PreH14 : (bn = (Zabs (b__mp_size)))) (PreH15 : (same_sign m b__mp_size )) (PreH16 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH17 : (an = (Zabs (a__mp_size)))) (PreH18 : (same_sign n a__mp_size )) (PreH19 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH20 : (same_sign l rsize )) (PreH21 : ((Zabs (rsize)) <= rcap)) (PreH22 : (rcap >= 0)) (PreH23 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH24 : (r__mp_d = rp)) (PreH25 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH26 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) (Zabs (b__mp_size)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) (Zabs (a__mp_size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) (-retval_2) )
.

Definition mpz_abs_sub_return_wit_5_r_eq_a :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= an)) (PreH3 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (za)) - (Zabs (zb)) ))) (PreH4 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH5 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH6 : (cmp > 0)) (PreH7 : ((Zabs (za)) > (Zabs (zb)))) (PreH8 : (cmp = 1)) (PreH9 : (an = (Zabs (rsize)))) (PreH10 : (bn = (Zabs (bsize)))) (PreH11 : (same_sign za rsize )) (PreH12 : (same_sign zb bsize )) (PreH13 : ((Zabs (rsize)) <= rcap_new)) (PreH14 : (0 <= rcap_new)) (PreH15 : (rcap_new <= INT_MAX)) (PreH16 : ((Zabs (bsize)) <= bcap)) (PreH17 : (an <= rcap_new)) (PreH18 : (a_2 = r)) (PreH19 : (r = a)),
  (mpd_store_Z_compact UINT_MOD rptr_new val_r_out retval_2 )
  **  (UIntArray.undef_seg rptr_new retval_2 an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) retval_2 )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (rsize <= INT_MAX)) (PreH2 : (rcap_new >= INT_MIN)) (PreH3 : (rsize >= INT_MIN)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= an)) (PreH6 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (za)) - (Zabs (zb)) ))) (PreH7 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH8 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH9 : (cmp > 0)) (PreH10 : ((Zabs (za)) > (Zabs (zb)))) (PreH11 : (cmp = 1)) (PreH12 : (an = (Zabs (rsize)))) (PreH13 : (bn = (Zabs (bsize)))) (PreH14 : (same_sign za rsize )) (PreH15 : (same_sign zb bsize )) (PreH16 : ((Zabs (rsize)) <= rcap_new)) (PreH17 : (0 <= rcap_new)) (PreH18 : (rcap_new <= INT_MAX)) (PreH19 : ((Zabs (bsize)) <= bcap)) (PreH20 : (an <= rcap_new)) (PreH21 : (a_2 = r)) (PreH22 : (r = a)),
  (mpd_store_Z_compact UINT_MOD rptr_new val_r_out retval_2 )
  **  (UIntArray.undef_seg rptr_new retval_2 an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new an rcap_new )
|--
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) retval_2 )
).

Definition mpz_abs_sub_return_wit_5_r_eq_a_split_goal_spatial :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (rsize <= INT_MAX)) (PreH2 : (rcap_new >= INT_MIN)) (PreH3 : (rsize >= INT_MIN)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= an)) (PreH6 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (za)) - (Zabs (zb)) ))) (PreH7 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH8 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH9 : (cmp > 0)) (PreH10 : ((Zabs (za)) > (Zabs (zb)))) (PreH11 : (cmp = 1)) (PreH12 : (an = (Zabs (rsize)))) (PreH13 : (bn = (Zabs (bsize)))) (PreH14 : (same_sign za rsize )) (PreH15 : (same_sign zb bsize )) (PreH16 : ((Zabs (rsize)) <= rcap_new)) (PreH17 : (0 <= rcap_new)) (PreH18 : (rcap_new <= INT_MAX)) (PreH19 : ((Zabs (bsize)) <= bcap)) (PreH20 : (an <= rcap_new)) (PreH21 : (a_2 = r)) (PreH22 : (r = a)),
  (mpd_store_Z_compact UINT_MOD rptr_new val_r_out retval_2 )
  **  (UIntArray.undef_seg rptr_new retval_2 an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new an rcap_new )
|--
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (store_Z_with_old_size a za ((Zabs (za)) - (Zabs (zb)) ) retval_2 )
.

Definition mpz_abs_sub_return_wit_6_non_alias :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= an)) (PreH3 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH4 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH5 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH6 : (cmp > 0)) (PreH7 : ((Zabs (n)) > (Zabs (m)))) (PreH8 : (cmp = 1)) (PreH9 : (bn = (Zabs (b__mp_size)))) (PreH10 : (same_sign m b__mp_size )) (PreH11 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH12 : (an = (Zabs (a__mp_size)))) (PreH13 : (same_sign n a__mp_size )) (PreH14 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH15 : (same_sign l rsize )) (PreH16 : ((Zabs (rsize)) <= rcap)) (PreH17 : (rcap >= 0)) (PreH18 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH19 : (r__mp_d = rp)) (PreH20 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH21 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 an )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  (store_Z a n )
  **  (store_Z b m )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval_2 )
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (r__mp_alloc >= INT_MIN)) (PreH4 : (rsize >= INT_MIN)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= an)) (PreH7 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH8 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH9 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH10 : (cmp > 0)) (PreH11 : ((Zabs (n)) > (Zabs (m)))) (PreH12 : (cmp = 1)) (PreH13 : (bn = (Zabs (b__mp_size)))) (PreH14 : (same_sign m b__mp_size )) (PreH15 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH16 : (an = (Zabs (a__mp_size)))) (PreH17 : (same_sign n a__mp_size )) (PreH18 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH19 : (same_sign l rsize )) (PreH20 : ((Zabs (rsize)) <= rcap)) (PreH21 : (rcap >= 0)) (PreH22 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH23 : (r__mp_d = rp)) (PreH24 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH25 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 an )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) (Zabs (b__mp_size)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) (Zabs (a__mp_size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval_2 )
).

Definition mpz_abs_sub_return_wit_6_non_alias_split_goal_spatial :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z) (retval_2: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (r__mp_alloc >= INT_MIN)) (PreH4 : (rsize >= INT_MIN)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= an)) (PreH7 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH8 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH9 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH10 : (cmp > 0)) (PreH11 : ((Zabs (n)) > (Zabs (m)))) (PreH12 : (cmp = 1)) (PreH13 : (bn = (Zabs (b__mp_size)))) (PreH14 : (same_sign m b__mp_size )) (PreH15 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH16 : (an = (Zabs (a__mp_size)))) (PreH17 : (same_sign n a__mp_size )) (PreH18 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH19 : (same_sign l rsize )) (PreH20 : ((Zabs (rsize)) <= rcap)) (PreH21 : (rcap >= 0)) (PreH22 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH23 : (r__mp_d = rp)) (PreH24 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH25 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z_compact UINT_MOD rp val_r_out retval_2 )
  **  (UIntArray.undef_seg rp retval_2 an )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) (Zabs (b__mp_size)) )
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) (Zabs (a__mp_size)) )
  **  (store_Z_remain_size r ((Zabs (n)) - (Zabs (m)) ) retval_2 )
.

Definition mpz_abs_sub_partial_solve_wit_1_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z)  (PreH1 : (r = a)) (PreH2 : (INT_MIN < rsize)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (INT_MIN < bsize)) (PreH5 : (bsize <= INT_MAX)) (PreH6 : (0 <= rcap)) (PreH7 : (rcap <= INT_MAX)) (PreH8 : (0 <= bcap)) (PreH9 : (bcap <= INT_MAX)) (PreH10 : ((Zabs (rsize)) <= rcap)) (PreH11 : (same_sign za rsize )) (PreH12 : ((Zabs (bsize)) <= bcap)) (PreH13 : (same_sign zb bsize )),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (INT_MIN < rsize) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (r = a) ”
  &&  “ (INT_MIN < rsize) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (INT_MIN < bsize) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (0 <= bcap) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (same_sign zb bsize ) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
.

Definition mpz_abs_sub_partial_solve_wit_2_non_alias :=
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

Definition mpz_abs_sub_partial_solve_wit_3_non_alias_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((( &( "an" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((( &( "an" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (INT_MIN < size) ”
).

Definition mpz_abs_sub_partial_solve_wit_3_non_alias_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((( &( "an" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (INT_MIN < size) ”
.

Definition mpz_abs_sub_partial_solve_wit_3_non_alias_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
|--
  “ (INT_MIN < size) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b m )
  **  (store_Z r l )
.

Definition mpz_abs_sub_partial_solve_wit_3_non_alias := mpz_abs_sub_partial_solve_wit_3_non_alias_pure -> mpz_abs_sub_partial_solve_wit_3_non_alias_aux.

Definition mpz_abs_sub_partial_solve_wit_4_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (rsize)))) (PreH2 : (r = a)) (PreH3 : (INT_MIN < rsize)) (PreH4 : (rsize <= INT_MAX)) (PreH5 : (INT_MIN < bsize)) (PreH6 : (bsize <= INT_MAX)) (PreH7 : (0 <= rcap)) (PreH8 : (rcap <= INT_MAX)) (PreH9 : (0 <= bcap)) (PreH10 : (bcap <= INT_MAX)) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (same_sign za rsize )) (PreH13 : ((Zabs (bsize)) <= bcap)) (PreH14 : (same_sign zb bsize )),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (INT_MIN < bsize) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (retval = (Zabs (rsize))) ”
  &&  “ (r = a) ”
  &&  “ (INT_MIN < rsize) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (INT_MIN < bsize) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (0 <= bcap) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (same_sign zb bsize ) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
.

Definition mpz_abs_sub_partial_solve_wit_5_non_alias :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (same_sign n size )) (PreH3 : ((Zabs (size)) <= cap)),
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
  &&  “ (retval = (Zabs (size))) ”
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

Definition mpz_abs_sub_partial_solve_wit_6_non_alias_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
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
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (size_2 <= INT_MAX) ”
  &&  “ (INT_MIN < size_2) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap_2 <= INT_MAX)) (PreH5 : (size_2 <= INT_MAX)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (cap >= INT_MIN)) (PreH8 : (size >= INT_MIN)) (PreH9 : (cap_2 >= INT_MIN)) (PreH10 : (size_2 >= INT_MIN)) (PreH11 : (same_sign m size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign n size )) (PreH15 : ((Zabs (size)) <= cap)),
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
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (INT_MIN < size_2) ”
).

Definition mpz_abs_sub_partial_solve_wit_6_non_alias_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (cap <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap_2 <= INT_MAX)) (PreH5 : (size_2 <= INT_MAX)) (PreH6 : (retval >= INT_MIN)) (PreH7 : (cap >= INT_MIN)) (PreH8 : (size >= INT_MIN)) (PreH9 : (cap_2 >= INT_MIN)) (PreH10 : (size_2 >= INT_MIN)) (PreH11 : (same_sign m size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign n size )) (PreH15 : ((Zabs (size)) <= cap)),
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
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |->_)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (INT_MIN < size_2) ”
.

Definition mpz_abs_sub_partial_solve_wit_6_non_alias_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign n size )) (PreH5 : ((Zabs (size)) <= cap)),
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
  “ (INT_MIN < size_2) ”
  &&  “ (size_2 <= INT_MAX) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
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

Definition mpz_abs_sub_partial_solve_wit_6_non_alias := mpz_abs_sub_partial_solve_wit_6_non_alias_pure -> mpz_abs_sub_partial_solve_wit_6_non_alias_aux.

Definition mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zabs (bsize)))) (PreH2 : (retval = (Zabs (rsize)))) (PreH3 : (r = a)) (PreH4 : (INT_MIN < rsize)) (PreH5 : (rsize <= INT_MAX)) (PreH6 : (INT_MIN < bsize)) (PreH7 : (bsize <= INT_MAX)) (PreH8 : (0 <= rcap)) (PreH9 : (rcap <= INT_MAX)) (PreH10 : (0 <= bcap)) (PreH11 : (bcap <= INT_MAX)) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (same_sign za rsize )) (PreH14 : ((Zabs (bsize)) <= bcap)) (PreH15 : (same_sign zb bsize )),
  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (retval_2 >= 0) ”
  &&  “ (retval >= 0) ”
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval_2 <= INT_MAX)) (PreH3 : (bcap >= INT_MIN)) (PreH4 : (bsize >= INT_MIN)) (PreH5 : (rcap >= INT_MIN)) (PreH6 : (rsize >= INT_MIN)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (retval_2 >= INT_MIN)) (PreH9 : (retval_2 = (Zabs (bsize)))) (PreH10 : (retval = (Zabs (rsize)))) (PreH11 : (r = a)) (PreH12 : (INT_MIN < rsize)) (PreH13 : (rsize <= INT_MAX)) (PreH14 : (INT_MIN < bsize)) (PreH15 : (bsize <= INT_MAX)) (PreH16 : (0 <= rcap)) (PreH17 : (rcap <= INT_MAX)) (PreH18 : (0 <= bcap)) (PreH19 : (bcap <= INT_MAX)) (PreH20 : ((Zabs (rsize)) <= rcap)) (PreH21 : (same_sign za rsize )) (PreH22 : ((Zabs (bsize)) <= bcap)) (PreH23 : (same_sign zb bsize )),
  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (retval >= 0) ”
  &&  “ (retval_2 >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval_2 <= INT_MAX)) (PreH3 : (bcap >= INT_MIN)) (PreH4 : (bsize >= INT_MIN)) (PreH5 : (rcap >= INT_MIN)) (PreH6 : (rsize >= INT_MIN)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (retval_2 >= INT_MIN)) (PreH9 : (retval_2 = (Zabs (bsize)))) (PreH10 : (retval = (Zabs (rsize)))) (PreH11 : (r = a)) (PreH12 : (INT_MIN < rsize)) (PreH13 : (rsize <= INT_MAX)) (PreH14 : (INT_MIN < bsize)) (PreH15 : (bsize <= INT_MAX)) (PreH16 : (0 <= rcap)) (PreH17 : (rcap <= INT_MAX)) (PreH18 : (0 <= bcap)) (PreH19 : (bcap <= INT_MAX)) (PreH20 : ((Zabs (rsize)) <= rcap)) (PreH21 : (same_sign za rsize )) (PreH22 : ((Zabs (bsize)) <= bcap)) (PreH23 : (same_sign zb bsize )),
  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (retval >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure_split_goal_2 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval_2 <= INT_MAX)) (PreH3 : (bcap >= INT_MIN)) (PreH4 : (bsize >= INT_MIN)) (PreH5 : (rcap >= INT_MIN)) (PreH6 : (rsize >= INT_MIN)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (retval_2 >= INT_MIN)) (PreH9 : (retval_2 = (Zabs (bsize)))) (PreH10 : (retval = (Zabs (rsize)))) (PreH11 : (r = a)) (PreH12 : (INT_MIN < rsize)) (PreH13 : (rsize <= INT_MAX)) (PreH14 : (INT_MIN < bsize)) (PreH15 : (bsize <= INT_MAX)) (PreH16 : (0 <= rcap)) (PreH17 : (rcap <= INT_MAX)) (PreH18 : (0 <= bcap)) (PreH19 : (bcap <= INT_MAX)) (PreH20 : ((Zabs (rsize)) <= rcap)) (PreH21 : (same_sign za rsize )) (PreH22 : ((Zabs (bsize)) <= bcap)) (PreH23 : (same_sign zb bsize )),
  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (retval_2 >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_7_r_eq_a_aux :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zabs (bsize)))) (PreH2 : (retval = (Zabs (rsize)))) (PreH3 : (r = a)) (PreH4 : (INT_MIN < rsize)) (PreH5 : (rsize <= INT_MAX)) (PreH6 : (INT_MIN < bsize)) (PreH7 : (bsize <= INT_MAX)) (PreH8 : (0 <= rcap)) (PreH9 : (rcap <= INT_MAX)) (PreH10 : (0 <= bcap)) (PreH11 : (bcap <= INT_MAX)) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (same_sign za rsize )) (PreH14 : ((Zabs (bsize)) <= bcap)) (PreH15 : (same_sign zb bsize )),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
|--
  “ (retval >= 0) ”
  &&  “ (retval_2 >= 0) ”
  &&  “ (retval_2 = (Zabs (bsize))) ”
  &&  “ (retval = (Zabs (rsize))) ”
  &&  “ (r = a) ”
  &&  “ (INT_MIN < rsize) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (INT_MIN < bsize) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (0 <= bcap) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (same_sign zb bsize ) ”
  &&  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) retval )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) retval_2 )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
.

Definition mpz_abs_sub_partial_solve_wit_7_r_eq_a := mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure -> mpz_abs_sub_partial_solve_wit_7_r_eq_a_aux.

Definition mpz_abs_sub_partial_solve_wit_8_non_alias_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zabs (size_2)))) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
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
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (retval_2 >= 0) ”
  &&  “ (retval >= 0) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval_2 <= INT_MAX)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (size <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (size_2 <= INT_MAX)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (retval_2 >= INT_MIN)) (PreH9 : (cap >= INT_MIN)) (PreH10 : (size >= INT_MIN)) (PreH11 : (cap_2 >= INT_MIN)) (PreH12 : (size_2 >= INT_MIN)) (PreH13 : (retval_2 = (Zabs (size_2)))) (PreH14 : (same_sign m size_2 )) (PreH15 : ((Zabs (size_2)) <= cap_2)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (same_sign n size )) (PreH18 : ((Zabs (size)) <= cap)),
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
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (retval >= 0) ”
  &&  “ (retval_2 >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_8_non_alias_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval_2 <= INT_MAX)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (size <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (size_2 <= INT_MAX)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (retval_2 >= INT_MIN)) (PreH9 : (cap >= INT_MIN)) (PreH10 : (size >= INT_MIN)) (PreH11 : (cap_2 >= INT_MIN)) (PreH12 : (size_2 >= INT_MIN)) (PreH13 : (retval_2 = (Zabs (size_2)))) (PreH14 : (same_sign m size_2 )) (PreH15 : ((Zabs (size_2)) <= cap_2)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (same_sign n size )) (PreH18 : ((Zabs (size)) <= cap)),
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
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (retval >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_8_non_alias_pure_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval_2 <= INT_MAX)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (size <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (size_2 <= INT_MAX)) (PreH7 : (retval >= INT_MIN)) (PreH8 : (retval_2 >= INT_MIN)) (PreH9 : (cap >= INT_MIN)) (PreH10 : (size >= INT_MIN)) (PreH11 : (cap_2 >= INT_MIN)) (PreH12 : (size_2 >= INT_MIN)) (PreH13 : (retval_2 = (Zabs (size_2)))) (PreH14 : (same_sign m size_2 )) (PreH15 : ((Zabs (size_2)) <= cap_2)) (PreH16 : (retval = (Zabs (size)))) (PreH17 : (same_sign n size )) (PreH18 : ((Zabs (size)) <= cap)),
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
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "cmp" ) )) # Int  |->_)
  **  ((( &( "bn" ) )) # Int  |-> retval_2)
  **  ((( &( "an" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  (store_Z r l )
|--
  “ (retval_2 >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_8_non_alias_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Zabs (size_2)))) (PreH2 : (same_sign m size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign n size )) (PreH6 : ((Zabs (size)) <= cap)),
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
  “ (retval >= 0) ”
  &&  “ (retval_2 >= 0) ”
  &&  “ (retval_2 = (Zabs (size_2))) ”
  &&  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) retval )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) retval_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z r l )
.

Definition mpz_abs_sub_partial_solve_wit_8_non_alias := mpz_abs_sub_partial_solve_wit_8_non_alias_pure -> mpz_abs_sub_partial_solve_wit_8_non_alias_aux.

Definition mpz_abs_sub_partial_solve_wit_9_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (0 <= rcap)) (PreH2 : (rcap <= INT_MAX)) (PreH3 : (0 <= bn)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an >= INT_MIN)) (PreH6 : (1 <= an)) (PreH7 : (an <= INT_MAX)) (PreH8 : (bcap <= INT_MAX)) (PreH9 : (bsize <= INT_MAX)) (PreH10 : (rsize <= INT_MAX)) (PreH11 : (bn <= INT_MAX)) (PreH12 : (cmp <= INT_MAX)) (PreH13 : (bcap >= INT_MIN)) (PreH14 : (bsize >= INT_MIN)) (PreH15 : (rcap >= INT_MIN)) (PreH16 : (rsize >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (za)) > (Zabs (zb)))) (PreH21 : (cmp = 1)) (PreH22 : (an = (Zabs (rsize)))) (PreH23 : (bn = (Zabs (bsize)))) (PreH24 : (same_sign za rsize )) (PreH25 : (same_sign zb bsize )) (PreH26 : ((Zabs (rsize)) <= rcap)) (PreH27 : (0 <= rcap)) (PreH28 : (rcap <= INT_MAX)) (PreH29 : ((Zabs (bsize)) <= bcap)) (PreH30 : (r = a)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (rcap >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (an >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (0 <= bn) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (1 <= an) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (cmp <= INT_MAX) ”
  &&  “ (bcap >= INT_MIN) ”
  &&  “ (bsize >= INT_MIN) ”
  &&  “ (rcap >= INT_MIN) ”
  &&  “ (rsize >= INT_MIN) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (cmp >= INT_MIN) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (za)) > (Zabs (zb))) ”
  &&  “ (cmp = 1) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
.

Definition mpz_abs_sub_partial_solve_wit_10_non_alias_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (cmp = 1)) (PreH4 : (bn = (Zabs (b__mp_size)))) (PreH5 : (same_sign m b__mp_size )) (PreH6 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH7 : (an = (Zabs (a__mp_size)))) (PreH8 : (same_sign n a__mp_size )) (PreH9 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH10 : ((Zabs (rsize)) <= rcap)) (PreH11 : (same_sign l rsize )) (PreH12 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (an <= INT_MAX) ”
  &&  “ (an >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : ((Zabs (rsize)) <= rcap)) (PreH29 : (same_sign l rsize )) (PreH30 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (an >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_10_non_alias_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : ((Zabs (rsize)) <= rcap)) (PreH29 : (same_sign l rsize )) (PreH30 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (an >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_10_non_alias_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (cmp = 1)) (PreH4 : (bn = (Zabs (b__mp_size)))) (PreH5 : (same_sign m b__mp_size )) (PreH6 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH7 : (an = (Zabs (a__mp_size)))) (PreH8 : (same_sign n a__mp_size )) (PreH9 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH10 : ((Zabs (rsize)) <= rcap)) (PreH11 : (same_sign l rsize )) (PreH12 : (rcap >= 0)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ (rcap >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (an >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
.

Definition mpz_abs_sub_partial_solve_wit_10_non_alias := mpz_abs_sub_partial_solve_wit_10_non_alias_pure -> mpz_abs_sub_partial_solve_wit_10_non_alias_aux.

Definition mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (za)) > (Zabs (zb)))) (PreH3 : (cmp = 1)) (PreH4 : (an = (Zabs (rsize)))) (PreH5 : (bn = (Zabs (bsize)))) (PreH6 : (same_sign za rsize )) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (rsize)) <= rcap_new)) (PreH9 : (0 <= rcap_new)) (PreH10 : (rcap_new <= INT_MAX)) (PreH11 : ((Zabs (bsize)) <= bcap)) (PreH12 : (an <= rcap_new)) (PreH13 : (a_2 = r)) (PreH14 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (bn <= INT_MAX) ”
  &&  “ (bn >= 0) ”
  &&  “ (an > 0) ”
  &&  “ (an >= bn) ”
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp > 0)) (PreH15 : ((Zabs (za)) > (Zabs (zb)))) (PreH16 : (cmp = 1)) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap_new)) (PreH22 : (0 <= rcap_new)) (PreH23 : (rcap_new <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (an <= rcap_new)) (PreH26 : (a_2 = r)) (PreH27 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp > 0)) (PreH15 : ((Zabs (za)) > (Zabs (zb)))) (PreH16 : (cmp = 1)) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap_new)) (PreH22 : (0 <= rcap_new)) (PreH23 : (rcap_new <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (an <= rcap_new)) (PreH26 : (a_2 = r)) (PreH27 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (an >= bn) ”
.

Definition mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_2 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp > 0)) (PreH15 : ((Zabs (za)) > (Zabs (zb)))) (PreH16 : (cmp = 1)) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap_new)) (PreH22 : (0 <= rcap_new)) (PreH23 : (rcap_new <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (an <= rcap_new)) (PreH26 : (a_2 = r)) (PreH27 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (an > 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_3 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp > 0)) (PreH15 : ((Zabs (za)) > (Zabs (zb)))) (PreH16 : (cmp = 1)) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap_new)) (PreH22 : (0 <= rcap_new)) (PreH23 : (rcap_new <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (an <= rcap_new)) (PreH26 : (a_2 = r)) (PreH27 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (bn >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_11_r_eq_a_aux :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (za)) > (Zabs (zb)))) (PreH3 : (cmp = 1)) (PreH4 : (an = (Zabs (rsize)))) (PreH5 : (bn = (Zabs (bsize)))) (PreH6 : (same_sign za rsize )) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (rsize)) <= rcap_new)) (PreH9 : (0 <= rcap_new)) (PreH10 : (rcap_new <= INT_MAX)) (PreH11 : ((Zabs (bsize)) <= bcap)) (PreH12 : (an <= rcap_new)) (PreH13 : (a_2 = r)) (PreH14 : (r = a)),
  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (rptr_new = rptr_new) ”
  &&  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (zb)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (za)) an ) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (za)) > (Zabs (zb))) ”
  &&  “ (cmp = 1) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_new) ”
  &&  “ (0 <= rcap_new) ”
  &&  “ (rcap_new <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (an <= rcap_new) ”
  &&  “ (a_2 = r) ”
  &&  “ (r = a) ”
  &&  (mpd_store_Z UINT_MOD rptr_new (Zabs (za)) an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
.

Definition mpz_abs_sub_partial_solve_wit_11_r_eq_a := mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure -> mpz_abs_sub_partial_solve_wit_11_r_eq_a_aux.

Definition mpz_abs_sub_partial_solve_wit_12_non_alias_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (cmp = 1)) (PreH4 : (bn = (Zabs (b__mp_size)))) (PreH5 : (same_sign m b__mp_size )) (PreH6 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH7 : (an = (Zabs (a__mp_size)))) (PreH8 : (same_sign n a__mp_size )) (PreH9 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH10 : (same_sign l rsize )) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (rcap >= 0)) (PreH13 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH14 : (r__mp_d = rp)) (PreH15 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH16 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (bn >= 0) ”
  &&  “ (an > 0) ”
  &&  “ (an >= bn) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : (same_sign l rsize )) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (rcap >= 0)) (PreH31 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH32 : (r__mp_d = rp)) (PreH33 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH34 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : (same_sign l rsize )) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (rcap >= 0)) (PreH31 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH32 : (r__mp_d = rp)) (PreH33 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH34 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (an >= bn) ”
.

Definition mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : (same_sign l rsize )) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (rcap >= 0)) (PreH31 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH32 : (r__mp_d = rp)) (PreH33 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH34 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (an > 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_3 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp > 0)) (PreH20 : ((Zabs (n)) > (Zabs (m)))) (PreH21 : (cmp = 1)) (PreH22 : (bn = (Zabs (b__mp_size)))) (PreH23 : (same_sign m b__mp_size )) (PreH24 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH25 : (an = (Zabs (a__mp_size)))) (PreH26 : (same_sign n a__mp_size )) (PreH27 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH28 : (same_sign l rsize )) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (rcap >= 0)) (PreH31 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH32 : (r__mp_d = rp)) (PreH33 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH34 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (bn >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_12_non_alias_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp > 0)) (PreH2 : ((Zabs (n)) > (Zabs (m)))) (PreH3 : (cmp = 1)) (PreH4 : (bn = (Zabs (b__mp_size)))) (PreH5 : (same_sign m b__mp_size )) (PreH6 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH7 : (an = (Zabs (a__mp_size)))) (PreH8 : (same_sign n a__mp_size )) (PreH9 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH10 : (same_sign l rsize )) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (rcap >= 0)) (PreH13 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH14 : (r__mp_d = rp)) (PreH15 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH16 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_full rp an )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (an >= bn) ”
  &&  “ (an > 0) ”
  &&  “ (bn >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n)) an ) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap))) ”
  &&  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_full rp an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
.

Definition mpz_abs_sub_partial_solve_wit_12_non_alias := mpz_abs_sub_partial_solve_wit_12_non_alias_pure -> mpz_abs_sub_partial_solve_wit_12_non_alias_aux.

Definition mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (za)) - (Zabs (zb)) ))) (PreH2 : (rptr_new = rptr_new)) (PreH3 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH4 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH5 : (cmp > 0)) (PreH6 : ((Zabs (za)) > (Zabs (zb)))) (PreH7 : (cmp = 1)) (PreH8 : (an = (Zabs (rsize)))) (PreH9 : (bn = (Zabs (bsize)))) (PreH10 : (same_sign za rsize )) (PreH11 : (same_sign zb bsize )) (PreH12 : ((Zabs (rsize)) <= rcap_new)) (PreH13 : (0 <= rcap_new)) (PreH14 : (rcap_new <= INT_MAX)) (PreH15 : ((Zabs (bsize)) <= bcap)) (PreH16 : (an <= rcap_new)) (PreH17 : (a_2 = r)) (PreH18 : (r = a)),
  (mpd_store_Z UINT_MOD rptr_new val_r_out an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= an) ”
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (za)) - (Zabs (zb)) ))) (PreH15 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH16 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH17 : (cmp > 0)) (PreH18 : ((Zabs (za)) > (Zabs (zb)))) (PreH19 : (cmp = 1)) (PreH20 : (an = (Zabs (rsize)))) (PreH21 : (bn = (Zabs (bsize)))) (PreH22 : (same_sign za rsize )) (PreH23 : (same_sign zb bsize )) (PreH24 : ((Zabs (rsize)) <= rcap_new)) (PreH25 : (0 <= rcap_new)) (PreH26 : (rcap_new <= INT_MAX)) (PreH27 : ((Zabs (bsize)) <= bcap)) (PreH28 : (an <= rcap_new)) (PreH29 : (a_2 = r)) (PreH30 : (r = a)),
  (mpd_store_Z UINT_MOD rptr_new val_r_out an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= an) ”
).

Definition mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (za)) - (Zabs (zb)) ))) (PreH15 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH16 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH17 : (cmp > 0)) (PreH18 : ((Zabs (za)) > (Zabs (zb)))) (PreH19 : (cmp = 1)) (PreH20 : (an = (Zabs (rsize)))) (PreH21 : (bn = (Zabs (bsize)))) (PreH22 : (same_sign za rsize )) (PreH23 : (same_sign zb bsize )) (PreH24 : ((Zabs (rsize)) <= rcap_new)) (PreH25 : (0 <= rcap_new)) (PreH26 : (rcap_new <= INT_MAX)) (PreH27 : ((Zabs (bsize)) <= bcap)) (PreH28 : (an <= rcap_new)) (PreH29 : (a_2 = r)) (PreH30 : (r = a)),
  (mpd_store_Z UINT_MOD rptr_new val_r_out an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= an) ”
.

Definition mpz_abs_sub_partial_solve_wit_13_r_eq_a_aux :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (za)) - (Zabs (zb)) ))) (PreH2 : (rptr_new = rptr_new)) (PreH3 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH4 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH5 : (cmp > 0)) (PreH6 : ((Zabs (za)) > (Zabs (zb)))) (PreH7 : (cmp = 1)) (PreH8 : (an = (Zabs (rsize)))) (PreH9 : (bn = (Zabs (bsize)))) (PreH10 : (same_sign za rsize )) (PreH11 : (same_sign zb bsize )) (PreH12 : ((Zabs (rsize)) <= rcap_new)) (PreH13 : (0 <= rcap_new)) (PreH14 : (rcap_new <= INT_MAX)) (PreH15 : ((Zabs (bsize)) <= bcap)) (PreH16 : (an <= rcap_new)) (PreH17 : (a_2 = r)) (PreH18 : (r = a)),
  (mpd_store_Z UINT_MOD rptr_new val_r_out an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= an) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (za)) - (Zabs (zb)) )) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (zb)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (za)) an ) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (za)) > (Zabs (zb))) ”
  &&  “ (cmp = 1) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_new) ”
  &&  “ (0 <= rcap_new) ”
  &&  “ (rcap_new <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (an <= rcap_new) ”
  &&  “ (a_2 = r) ”
  &&  “ (r = a) ”
  &&  (mpd_store_Z UINT_MOD rptr_new val_r_out an )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new an rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
.

Definition mpz_abs_sub_partial_solve_wit_13_r_eq_a := mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure -> mpz_abs_sub_partial_solve_wit_13_r_eq_a_aux.

Definition mpz_abs_sub_partial_solve_wit_14_non_alias_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH4 : (cmp > 0)) (PreH5 : ((Zabs (n)) > (Zabs (m)))) (PreH6 : (cmp = 1)) (PreH7 : (bn = (Zabs (b__mp_size)))) (PreH8 : (same_sign m b__mp_size )) (PreH9 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH10 : (an = (Zabs (a__mp_size)))) (PreH11 : (same_sign n a__mp_size )) (PreH12 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH13 : (same_sign l rsize )) (PreH14 : ((Zabs (rsize)) <= rcap)) (PreH15 : (rcap >= 0)) (PreH16 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH17 : (r__mp_d = rp)) (PreH18 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH19 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (0 <= an) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH20 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH21 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH22 : (cmp > 0)) (PreH23 : ((Zabs (n)) > (Zabs (m)))) (PreH24 : (cmp = 1)) (PreH25 : (bn = (Zabs (b__mp_size)))) (PreH26 : (same_sign m b__mp_size )) (PreH27 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH28 : (an = (Zabs (a__mp_size)))) (PreH29 : (same_sign n a__mp_size )) (PreH30 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH31 : (same_sign l rsize )) (PreH32 : ((Zabs (rsize)) <= rcap)) (PreH33 : (rcap >= 0)) (PreH34 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH35 : (r__mp_d = rp)) (PreH36 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH37 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (0 <= an) ”
).

Definition mpz_abs_sub_partial_solve_wit_14_non_alias_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH20 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH21 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH22 : (cmp > 0)) (PreH23 : ((Zabs (n)) > (Zabs (m)))) (PreH24 : (cmp = 1)) (PreH25 : (bn = (Zabs (b__mp_size)))) (PreH26 : (same_sign m b__mp_size )) (PreH27 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH28 : (an = (Zabs (a__mp_size)))) (PreH29 : (same_sign n a__mp_size )) (PreH30 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH31 : (same_sign l rsize )) (PreH32 : ((Zabs (rsize)) <= rcap)) (PreH33 : (rcap >= 0)) (PreH34 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH35 : (r__mp_d = rp)) (PreH36 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH37 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (0 <= an) ”
.

Definition mpz_abs_sub_partial_solve_wit_14_non_alias_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH4 : (cmp > 0)) (PreH5 : ((Zabs (n)) > (Zabs (m)))) (PreH6 : (cmp = 1)) (PreH7 : (bn = (Zabs (b__mp_size)))) (PreH8 : (same_sign m b__mp_size )) (PreH9 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH10 : (an = (Zabs (a__mp_size)))) (PreH11 : (same_sign n a__mp_size )) (PreH12 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH13 : (same_sign l rsize )) (PreH14 : ((Zabs (rsize)) <= rcap)) (PreH15 : (rcap >= 0)) (PreH16 : (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap)))) (PreH17 : (r__mp_d = rp)) (PreH18 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH19 : (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
|--
  “ (0 <= an) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (an)) ) ) = ((Zabs (n)) - (Zabs (m)) )) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n)) an ) ”
  &&  “ (cmp > 0) ”
  &&  “ ((Zabs (n)) > (Zabs (m))) ”
  &&  “ (cmp = 1) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (an) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (an < (Z.max ((Z.max ((an + 1 )) (1))) (rcap))) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out an )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp an (Z.max ((Z.max (an) (1))) (rcap)) )
.

Definition mpz_abs_sub_partial_solve_wit_14_non_alias := mpz_abs_sub_partial_solve_wit_14_non_alias_pure -> mpz_abs_sub_partial_solve_wit_14_non_alias_aux.

Definition mpz_abs_sub_partial_solve_wit_15_r_eq_a :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (bptr: Z) (bsize: Z) (bcap: Z) (cmp: Z) (an: Z) (bn: Z)  (PreH1 : (0 <= rcap)) (PreH2 : (rcap <= INT_MAX)) (PreH3 : (0 <= an)) (PreH4 : (an <= INT_MAX)) (PreH5 : (bn >= INT_MIN)) (PreH6 : (1 <= bn)) (PreH7 : (bn <= INT_MAX)) (PreH8 : (bcap <= INT_MAX)) (PreH9 : (bsize <= INT_MAX)) (PreH10 : (rsize <= INT_MAX)) (PreH11 : (an <= INT_MAX)) (PreH12 : (cmp <= INT_MAX)) (PreH13 : (bcap >= INT_MIN)) (PreH14 : (bsize >= INT_MIN)) (PreH15 : (rcap >= INT_MIN)) (PreH16 : (rsize >= INT_MIN)) (PreH17 : (an >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : ((Zabs (za)) < (Zabs (zb)))) (PreH21 : (cmp = (-1))) (PreH22 : (an = (Zabs (rsize)))) (PreH23 : (bn = (Zabs (bsize)))) (PreH24 : (same_sign za rsize )) (PreH25 : (same_sign zb bsize )) (PreH26 : ((Zabs (rsize)) <= rcap)) (PreH27 : (0 <= rcap)) (PreH28 : (rcap <= INT_MAX)) (PreH29 : ((Zabs (bsize)) <= bcap)) (PreH30 : (r = a)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (rcap >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (bn >= 0) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (0 <= an) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (bn >= INT_MIN) ”
  &&  “ (1 <= bn) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (bcap <= INT_MAX) ”
  &&  “ (bsize <= INT_MAX) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (cmp <= INT_MAX) ”
  &&  “ (bcap >= INT_MIN) ”
  &&  “ (bsize >= INT_MIN) ”
  &&  “ (rcap >= INT_MIN) ”
  &&  “ (rsize >= INT_MIN) ”
  &&  “ (an >= INT_MIN) ”
  &&  “ (cmp >= INT_MIN) ”
  &&  “ (cmp < 0) ”
  &&  “ ((Zabs (za)) < (Zabs (zb))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (0 <= rcap) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (r = a) ”
  &&  (mpd_store_Z_compact UINT_MOD rptr (Zabs (za)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
.

Definition mpz_abs_sub_partial_solve_wit_16_non_alias_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp < 0)) (PreH2 : (cmp <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (cmp = (-1))) (PreH5 : (bn = (Zabs (b__mp_size)))) (PreH6 : (same_sign m b__mp_size )) (PreH7 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH8 : (an = (Zabs (a__mp_size)))) (PreH9 : (same_sign n a__mp_size )) (PreH10 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (same_sign l rsize )) (PreH13 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (bn <= INT_MAX) ”
  &&  “ (bn >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (same_sign l rsize )) (PreH31 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (bn >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_16_non_alias_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (rcap <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (rcap >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : ((Zabs (rsize)) <= rcap)) (PreH30 : (same_sign l rsize )) (PreH31 : (rcap >= 0)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
|--
  “ (bn >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_16_non_alias_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rptr: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp < 0)) (PreH2 : (cmp <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (cmp = (-1))) (PreH5 : (bn = (Zabs (b__mp_size)))) (PreH6 : (same_sign m b__mp_size )) (PreH7 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH8 : (an = (Zabs (a__mp_size)))) (PreH9 : (same_sign n a__mp_size )) (PreH10 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH11 : ((Zabs (rsize)) <= rcap)) (PreH12 : (same_sign l rsize )) (PreH13 : (rcap >= 0)),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
|--
  “ (rcap >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (bn >= 0) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ (rcap >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD rptr (Zabs (l)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
.

Definition mpz_abs_sub_partial_solve_wit_16_non_alias := mpz_abs_sub_partial_solve_wit_16_non_alias_pure -> mpz_abs_sub_partial_solve_wit_16_non_alias_aux.

Definition mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (cmp < 0)) (PreH2 : ((Zabs (za)) < (Zabs (zb)))) (PreH3 : (cmp = (-1))) (PreH4 : (an = (Zabs (rsize)))) (PreH5 : (bn = (Zabs (bsize)))) (PreH6 : (same_sign za rsize )) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (rsize)) <= rcap_new)) (PreH9 : (0 <= rcap_new)) (PreH10 : (rcap_new <= INT_MAX)) (PreH11 : ((Zabs (bsize)) <= bcap)) (PreH12 : (bn <= rcap_new)) (PreH13 : (a_2 = r)) (PreH14 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an bn )
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (an >= 0) ”
  &&  “ (bn > 0) ”
  &&  “ (bn >= an) ”
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp < 0)) (PreH15 : ((Zabs (za)) < (Zabs (zb)))) (PreH16 : (cmp = (-1))) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap_new)) (PreH22 : (0 <= rcap_new)) (PreH23 : (rcap_new <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (bn <= rcap_new)) (PreH26 : (a_2 = r)) (PreH27 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an bn )
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (bn >= an) ”
  &&  “ (bn > 0) ”
  &&  “ (an >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp < 0)) (PreH15 : ((Zabs (za)) < (Zabs (zb)))) (PreH16 : (cmp = (-1))) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap_new)) (PreH22 : (0 <= rcap_new)) (PreH23 : (rcap_new <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (bn <= rcap_new)) (PreH26 : (a_2 = r)) (PreH27 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an bn )
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (bn >= an) ”
.

Definition mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_2 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp < 0)) (PreH15 : ((Zabs (za)) < (Zabs (zb)))) (PreH16 : (cmp = (-1))) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap_new)) (PreH22 : (0 <= rcap_new)) (PreH23 : (rcap_new <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (bn <= rcap_new)) (PreH26 : (a_2 = r)) (PreH27 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an bn )
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (bn > 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_3 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : (cmp < 0)) (PreH15 : ((Zabs (za)) < (Zabs (zb)))) (PreH16 : (cmp = (-1))) (PreH17 : (an = (Zabs (rsize)))) (PreH18 : (bn = (Zabs (bsize)))) (PreH19 : (same_sign za rsize )) (PreH20 : (same_sign zb bsize )) (PreH21 : ((Zabs (rsize)) <= rcap_new)) (PreH22 : (0 <= rcap_new)) (PreH23 : (rcap_new <= INT_MAX)) (PreH24 : ((Zabs (bsize)) <= bcap)) (PreH25 : (bn <= rcap_new)) (PreH26 : (a_2 = r)) (PreH27 : (r = a)),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an bn )
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (an >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_17_r_eq_a_aux :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z)  (PreH1 : (cmp < 0)) (PreH2 : ((Zabs (za)) < (Zabs (zb)))) (PreH3 : (cmp = (-1))) (PreH4 : (an = (Zabs (rsize)))) (PreH5 : (bn = (Zabs (bsize)))) (PreH6 : (same_sign za rsize )) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (rsize)) <= rcap_new)) (PreH9 : (0 <= rcap_new)) (PreH10 : (rcap_new <= INT_MAX)) (PreH11 : ((Zabs (bsize)) <= bcap)) (PreH12 : (bn <= rcap_new)) (PreH13 : (a_2 = r)) (PreH14 : (r = a)),
  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (mpd_store_Z_compact UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an bn )
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) bn )
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (rptr_new = rptr_new) ”
  &&  “ (bn >= an) ”
  &&  “ (bn > 0) ”
  &&  “ (an >= 0) ”
  &&  “ (bn <= INT_MAX) ”
  &&  “ (an <= INT_MAX) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (zb)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (za)) an ) ”
  &&  “ (cmp < 0) ”
  &&  “ ((Zabs (za)) < (Zabs (zb))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_new) ”
  &&  “ (0 <= rcap_new) ”
  &&  “ (rcap_new <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (bn <= rcap_new) ”
  &&  “ (a_2 = r) ”
  &&  “ (r = a) ”
  &&  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  (mpd_store_Z UINT_MOD rptr_new (Zabs (za)) an )
  **  (UIntArray.undef_seg rptr_new an bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
.

Definition mpz_abs_sub_partial_solve_wit_17_r_eq_a := mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure -> mpz_abs_sub_partial_solve_wit_17_r_eq_a_aux.

Definition mpz_abs_sub_partial_solve_wit_18_non_alias_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp < 0)) (PreH2 : (cmp <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (cmp = (-1))) (PreH5 : (bn = (Zabs (b__mp_size)))) (PreH6 : (same_sign m b__mp_size )) (PreH7 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH8 : (an = (Zabs (a__mp_size)))) (PreH9 : (same_sign n a__mp_size )) (PreH10 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH11 : (same_sign l rsize )) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (rcap >= 0)) (PreH14 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH15 : (r__mp_d = rp)) (PreH16 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH17 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (an >= 0) ”
  &&  “ (bn > 0) ”
  &&  “ (bn >= an) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : (same_sign l rsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (rcap >= 0)) (PreH32 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH33 : (r__mp_d = rp)) (PreH34 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH35 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (bn >= an) ”
  &&  “ (bn > 0) ”
  &&  “ (an >= 0) ”
).

Definition mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : (same_sign l rsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (rcap >= 0)) (PreH32 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH33 : (r__mp_d = rp)) (PreH34 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH35 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (bn >= an) ”
.

Definition mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_2 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : (same_sign l rsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (rcap >= 0)) (PreH32 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH33 : (r__mp_d = rp)) (PreH34 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH35 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (bn > 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_3 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : (cmp < 0)) (PreH20 : (cmp <= 0)) (PreH21 : ((Zabs (n)) < (Zabs (m)))) (PreH22 : (cmp = (-1))) (PreH23 : (bn = (Zabs (b__mp_size)))) (PreH24 : (same_sign m b__mp_size )) (PreH25 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH26 : (an = (Zabs (a__mp_size)))) (PreH27 : (same_sign n a__mp_size )) (PreH28 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH29 : (same_sign l rsize )) (PreH30 : ((Zabs (rsize)) <= rcap)) (PreH31 : (rcap >= 0)) (PreH32 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH33 : (r__mp_d = rp)) (PreH34 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH35 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (an >= 0) ”
.

Definition mpz_abs_sub_partial_solve_wit_18_non_alias_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z)  (PreH1 : (cmp < 0)) (PreH2 : (cmp <= 0)) (PreH3 : ((Zabs (n)) < (Zabs (m)))) (PreH4 : (cmp = (-1))) (PreH5 : (bn = (Zabs (b__mp_size)))) (PreH6 : (same_sign m b__mp_size )) (PreH7 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH8 : (an = (Zabs (a__mp_size)))) (PreH9 : (same_sign n a__mp_size )) (PreH10 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH11 : (same_sign l rsize )) (PreH12 : ((Zabs (rsize)) <= rcap)) (PreH13 : (rcap >= 0)) (PreH14 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH15 : (r__mp_d = rp)) (PreH16 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH17 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  (mpd_store_Z_compact UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (mpd_store_Z_compact UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_full rp bn )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (bn >= an) ”
  &&  “ (bn > 0) ”
  &&  “ (an >= 0) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n)) an ) ”
  &&  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap))) ”
  &&  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (UIntArray.undef_full rp bn )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
.

Definition mpz_abs_sub_partial_solve_wit_18_non_alias := mpz_abs_sub_partial_solve_wit_18_non_alias_pure -> mpz_abs_sub_partial_solve_wit_18_non_alias_aux.

Definition mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure :=
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (zb)) - (Zabs (za)) ))) (PreH2 : (rptr_new = rptr_new)) (PreH3 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH4 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH5 : (cmp < 0)) (PreH6 : ((Zabs (za)) < (Zabs (zb)))) (PreH7 : (cmp = (-1))) (PreH8 : (an = (Zabs (rsize)))) (PreH9 : (bn = (Zabs (bsize)))) (PreH10 : (same_sign za rsize )) (PreH11 : (same_sign zb bsize )) (PreH12 : ((Zabs (rsize)) <= rcap_new)) (PreH13 : (0 <= rcap_new)) (PreH14 : (rcap_new <= INT_MAX)) (PreH15 : ((Zabs (bsize)) <= bcap)) (PreH16 : (bn <= rcap_new)) (PreH17 : (a_2 = r)) (PreH18 : (r = a)),
  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  (mpd_store_Z UINT_MOD rptr_new val_r_out bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= bn) ”
) \/
(
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (zb)) - (Zabs (za)) ))) (PreH15 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH16 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH17 : (cmp < 0)) (PreH18 : ((Zabs (za)) < (Zabs (zb)))) (PreH19 : (cmp = (-1))) (PreH20 : (an = (Zabs (rsize)))) (PreH21 : (bn = (Zabs (bsize)))) (PreH22 : (same_sign za rsize )) (PreH23 : (same_sign zb bsize )) (PreH24 : ((Zabs (rsize)) <= rcap_new)) (PreH25 : (0 <= rcap_new)) (PreH26 : (rcap_new <= INT_MAX)) (PreH27 : ((Zabs (bsize)) <= bcap)) (PreH28 : (bn <= rcap_new)) (PreH29 : (a_2 = r)) (PreH30 : (r = a)),
  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  (mpd_store_Z UINT_MOD rptr_new val_r_out bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= bn) ”
).

Definition mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure_split_goal_1 :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (bcap <= INT_MAX)) (PreH2 : (bsize <= INT_MAX)) (PreH3 : (rsize <= INT_MAX)) (PreH4 : (bn <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (cmp <= INT_MAX)) (PreH7 : (bcap >= INT_MIN)) (PreH8 : (bsize >= INT_MIN)) (PreH9 : (rcap_new >= INT_MIN)) (PreH10 : (rsize >= INT_MIN)) (PreH11 : (bn >= INT_MIN)) (PreH12 : (an >= INT_MIN)) (PreH13 : (cmp >= INT_MIN)) (PreH14 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (zb)) - (Zabs (za)) ))) (PreH15 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH16 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH17 : (cmp < 0)) (PreH18 : ((Zabs (za)) < (Zabs (zb)))) (PreH19 : (cmp = (-1))) (PreH20 : (an = (Zabs (rsize)))) (PreH21 : (bn = (Zabs (bsize)))) (PreH22 : (same_sign za rsize )) (PreH23 : (same_sign zb bsize )) (PreH24 : ((Zabs (rsize)) <= rcap_new)) (PreH25 : (0 <= rcap_new)) (PreH26 : (rcap_new <= INT_MAX)) (PreH27 : ((Zabs (bsize)) <= bcap)) (PreH28 : (bn <= rcap_new)) (PreH29 : (a_2 = r)) (PreH30 : (r = a)),
  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  (mpd_store_Z UINT_MOD rptr_new val_r_out bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((( &( "a" ) )) # Ptr  |-> a_2)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "rp" ) )) # Ptr  |-> rptr_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= bn) ”
.

Definition mpz_abs_sub_partial_solve_wit_19_r_eq_a_aux :=
forall (za: Z) (zb: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (bptr: Z) (bsize: Z) (bcap: Z) (rptr_new: Z) (rcap_new: Z) (cmp: Z) (an: Z) (bn: Z) (a_2: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (zb)) - (Zabs (za)) ))) (PreH2 : (rptr_new = rptr_new)) (PreH3 : (is_compact_Z UINT_MOD (Zabs (zb)) bn )) (PreH4 : (is_compact_Z UINT_MOD (Zabs (za)) an )) (PreH5 : (cmp < 0)) (PreH6 : ((Zabs (za)) < (Zabs (zb)))) (PreH7 : (cmp = (-1))) (PreH8 : (an = (Zabs (rsize)))) (PreH9 : (bn = (Zabs (bsize)))) (PreH10 : (same_sign za rsize )) (PreH11 : (same_sign zb bsize )) (PreH12 : ((Zabs (rsize)) <= rcap_new)) (PreH13 : (0 <= rcap_new)) (PreH14 : (rcap_new <= INT_MAX)) (PreH15 : ((Zabs (bsize)) <= bcap)) (PreH16 : (bn <= rcap_new)) (PreH17 : (a_2 = r)) (PreH18 : (r = a)),
  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  (mpd_store_Z UINT_MOD rptr_new val_r_out bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
|--
  “ (0 <= bn) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (zb)) - (Zabs (za)) )) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (zb)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (za)) an ) ”
  &&  “ (cmp < 0) ”
  &&  “ ((Zabs (za)) < (Zabs (zb))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (an = (Zabs (rsize))) ”
  &&  “ (bn = (Zabs (bsize))) ”
  &&  “ (same_sign za rsize ) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_new) ”
  &&  “ (0 <= rcap_new) ”
  &&  “ (rcap_new <= INT_MAX) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  “ (bn <= rcap_new) ”
  &&  “ (a_2 = r) ”
  &&  “ (r = a) ”
  &&  (mpd_store_Z UINT_MOD rptr_new val_r_out bn )
  **  (mpd_store_Z UINT_MOD bptr (Zabs (zb)) bn )
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> rcap_new)
  **  ((&(((RE_const (a_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rptr_new)
  **  (UIntArray.undef_seg rptr_new bn rcap_new )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  (UIntArray.undef_seg bptr bn bcap )
.

Definition mpz_abs_sub_partial_solve_wit_19_r_eq_a := mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure -> mpz_abs_sub_partial_solve_wit_19_r_eq_a_aux.

Definition mpz_abs_sub_partial_solve_wit_20_non_alias_pure :=
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH4 : (cmp < 0)) (PreH5 : (cmp <= 0)) (PreH6 : ((Zabs (n)) < (Zabs (m)))) (PreH7 : (cmp = (-1))) (PreH8 : (bn = (Zabs (b__mp_size)))) (PreH9 : (same_sign m b__mp_size )) (PreH10 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH11 : (an = (Zabs (a__mp_size)))) (PreH12 : (same_sign n a__mp_size )) (PreH13 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH14 : (same_sign l rsize )) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (rcap >= 0)) (PreH17 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH18 : (r__mp_d = rp)) (PreH19 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH20 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (0 <= bn) ”
) \/
(
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH20 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH21 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH22 : (cmp < 0)) (PreH23 : (cmp <= 0)) (PreH24 : ((Zabs (n)) < (Zabs (m)))) (PreH25 : (cmp = (-1))) (PreH26 : (bn = (Zabs (b__mp_size)))) (PreH27 : (same_sign m b__mp_size )) (PreH28 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH29 : (an = (Zabs (a__mp_size)))) (PreH30 : (same_sign n a__mp_size )) (PreH31 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH32 : (same_sign l rsize )) (PreH33 : ((Zabs (rsize)) <= rcap)) (PreH34 : (rcap >= 0)) (PreH35 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH36 : (r__mp_d = rp)) (PreH37 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH38 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (0 <= bn) ”
).

Definition mpz_abs_sub_partial_solve_wit_20_non_alias_pure_split_goal_1 :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : (r__mp_alloc <= INT_MAX)) (PreH2 : (rsize <= INT_MAX)) (PreH3 : (a__mp_alloc <= INT_MAX)) (PreH4 : (a__mp_size <= INT_MAX)) (PreH5 : (an <= INT_MAX)) (PreH6 : (b__mp_alloc <= INT_MAX)) (PreH7 : (b__mp_size <= INT_MAX)) (PreH8 : (bn <= INT_MAX)) (PreH9 : (cmp <= INT_MAX)) (PreH10 : (r__mp_alloc >= INT_MIN)) (PreH11 : (rsize >= INT_MIN)) (PreH12 : (a__mp_alloc >= INT_MIN)) (PreH13 : (a__mp_size >= INT_MIN)) (PreH14 : (an >= INT_MIN)) (PreH15 : (b__mp_alloc >= INT_MIN)) (PreH16 : (b__mp_size >= INT_MIN)) (PreH17 : (bn >= INT_MIN)) (PreH18 : (cmp >= INT_MIN)) (PreH19 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH20 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH21 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH22 : (cmp < 0)) (PreH23 : (cmp <= 0)) (PreH24 : ((Zabs (n)) < (Zabs (m)))) (PreH25 : (cmp = (-1))) (PreH26 : (bn = (Zabs (b__mp_size)))) (PreH27 : (same_sign m b__mp_size )) (PreH28 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH29 : (an = (Zabs (a__mp_size)))) (PreH30 : (same_sign n a__mp_size )) (PreH31 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH32 : (same_sign l rsize )) (PreH33 : ((Zabs (rsize)) <= rcap)) (PreH34 : (rcap >= 0)) (PreH35 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH36 : (r__mp_d = rp)) (PreH37 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH38 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  ((( &( "cmp" ) )) # Int  |-> cmp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (0 <= bn) ”
.

Definition mpz_abs_sub_partial_solve_wit_20_non_alias_aux :=
forall (n: Z) (m: Z) (l: Z) (r: Z) (a: Z) (b: Z) (rsize: Z) (rcap: Z) (cmp: Z) (bn: Z) (b__mp_size: Z) (b__mp_alloc: Z) (an: Z) (a__mp_size: Z) (a__mp_alloc: Z) (r__mp_alloc: Z) (r__mp_d: Z) (rp: Z) (a__mp_d: Z) (b__mp_d: Z) (retval: Z) (val_r_out: Z)  (PreH1 : ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) ))) (PreH2 : (is_compact_Z UINT_MOD (Zabs (m)) bn )) (PreH3 : (is_compact_Z UINT_MOD (Zabs (n)) an )) (PreH4 : (cmp < 0)) (PreH5 : (cmp <= 0)) (PreH6 : ((Zabs (n)) < (Zabs (m)))) (PreH7 : (cmp = (-1))) (PreH8 : (bn = (Zabs (b__mp_size)))) (PreH9 : (same_sign m b__mp_size )) (PreH10 : ((Zabs (b__mp_size)) <= b__mp_alloc)) (PreH11 : (an = (Zabs (a__mp_size)))) (PreH12 : (same_sign n a__mp_size )) (PreH13 : ((Zabs (a__mp_size)) <= a__mp_alloc)) (PreH14 : (same_sign l rsize )) (PreH15 : ((Zabs (rsize)) <= rcap)) (PreH16 : (rcap >= 0)) (PreH17 : (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap)))) (PreH18 : (r__mp_d = rp)) (PreH19 : (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) )) (PreH20 : (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap)))),
  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
|--
  “ (0 <= bn) ”
  &&  “ ((val_r_out - (retval * (Z.pow (UINT_MOD) (bn)) ) ) = ((Zabs (m)) - (Zabs (n)) )) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (m)) bn ) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (n)) an ) ”
  &&  “ (cmp < 0) ”
  &&  “ (cmp <= 0) ”
  &&  “ ((Zabs (n)) < (Zabs (m))) ”
  &&  “ (cmp = (-1)) ”
  &&  “ (bn = (Zabs (b__mp_size))) ”
  &&  “ (same_sign m b__mp_size ) ”
  &&  “ ((Zabs (b__mp_size)) <= b__mp_alloc) ”
  &&  “ (an = (Zabs (a__mp_size))) ”
  &&  “ (same_sign n a__mp_size ) ”
  &&  “ ((Zabs (a__mp_size)) <= a__mp_alloc) ”
  &&  “ (same_sign l rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (r__mp_alloc = (Z.max ((Z.max (bn) (1))) (rcap))) ”
  &&  “ (r__mp_d = rp) ”
  &&  “ (is_compact_Z UINT_MOD (Zabs (l)) (Zabs (rsize)) ) ”
  &&  “ (bn < (Z.max ((Z.max ((bn + 1 )) (1))) (rcap))) ”
  &&  (mpd_store_Z UINT_MOD rp val_r_out bn )
  **  (mpd_store_Z UINT_MOD b__mp_d (Zabs (m)) bn )
  **  (mpd_store_Z UINT_MOD a__mp_d (Zabs (n)) an )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b__mp_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> b__mp_alloc)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a__mp_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> a__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> a__mp_d)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> b__mp_d)
  **  (UIntArray.undef_seg b__mp_d (Zabs (b__mp_size)) b__mp_alloc )
  **  (UIntArray.undef_seg a__mp_d (Zabs (a__mp_size)) a__mp_alloc )
  **  (UIntArray.undef_seg rp bn (Z.max ((Z.max (bn) (1))) (rcap)) )
.

Definition mpz_abs_sub_partial_solve_wit_20_non_alias := mpz_abs_sub_partial_solve_wit_20_non_alias_pure -> mpz_abs_sub_partial_solve_wit_20_non_alias_aux.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_abs_sub_safety_wit_1_r_eq_a : mpz_abs_sub_safety_wit_1_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_2_r_eq_a : mpz_abs_sub_safety_wit_2_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_3_r_eq_a : mpz_abs_sub_safety_wit_3_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_4_non_alias : mpz_abs_sub_safety_wit_4_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_5_non_alias : mpz_abs_sub_safety_wit_5_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_6_non_alias : mpz_abs_sub_safety_wit_6_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_7_r_eq_a : mpz_abs_sub_safety_wit_7_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_8_r_eq_a : mpz_abs_sub_safety_wit_8_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_9_r_eq_a : mpz_abs_sub_safety_wit_9_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_10_non_alias : mpz_abs_sub_safety_wit_10_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_11_non_alias : mpz_abs_sub_safety_wit_11_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_12_non_alias : mpz_abs_sub_safety_wit_12_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_13_r_eq_a : mpz_abs_sub_safety_wit_13_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_14_r_eq_a : mpz_abs_sub_safety_wit_14_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_15_non_alias : mpz_abs_sub_safety_wit_15_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_16_non_alias : mpz_abs_sub_safety_wit_16_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_17_r_eq_a : mpz_abs_sub_safety_wit_17_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_18_r_eq_a : mpz_abs_sub_safety_wit_18_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_19_non_alias : mpz_abs_sub_safety_wit_19_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_20_non_alias : mpz_abs_sub_safety_wit_20_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_21_non_alias : mpz_abs_sub_safety_wit_21_non_alias.
Axiom proof_of_mpz_abs_sub_safety_wit_22_r_eq_a : mpz_abs_sub_safety_wit_22_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_23_r_eq_a : mpz_abs_sub_safety_wit_23_r_eq_a.
Axiom proof_of_mpz_abs_sub_safety_wit_24_non_alias : mpz_abs_sub_safety_wit_24_non_alias.
Axiom proof_of_mpz_abs_sub_entail_wit_1_r_eq_a : mpz_abs_sub_entail_wit_1_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_2_r_eq_a : mpz_abs_sub_entail_wit_2_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_3_r_eq_a : mpz_abs_sub_entail_wit_3_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_4_r_eq_a : mpz_abs_sub_entail_wit_4_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_5_r_eq_a : mpz_abs_sub_entail_wit_5_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_6_non_alias : mpz_abs_sub_entail_wit_6_non_alias.
Axiom proof_of_mpz_abs_sub_entail_wit_7_non_alias : mpz_abs_sub_entail_wit_7_non_alias.
Axiom proof_of_mpz_abs_sub_entail_wit_8_r_eq_a : mpz_abs_sub_entail_wit_8_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_9_r_eq_a : mpz_abs_sub_entail_wit_9_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_10_r_eq_a : mpz_abs_sub_entail_wit_10_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_11_r_eq_a : mpz_abs_sub_entail_wit_11_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_12_r_eq_a : mpz_abs_sub_entail_wit_12_r_eq_a.
Axiom proof_of_mpz_abs_sub_entail_wit_13_non_alias : mpz_abs_sub_entail_wit_13_non_alias.
Axiom proof_of_mpz_abs_sub_entail_wit_14_non_alias : mpz_abs_sub_entail_wit_14_non_alias.
Axiom proof_of_mpz_abs_sub_entail_wit_15_r_eq_a : mpz_abs_sub_entail_wit_15_r_eq_a.
Axiom proof_of_mpz_abs_sub_return_wit_1_r_eq_a : mpz_abs_sub_return_wit_1_r_eq_a.
Axiom proof_of_mpz_abs_sub_return_wit_2_non_alias : mpz_abs_sub_return_wit_2_non_alias.
Axiom proof_of_mpz_abs_sub_return_wit_3_r_eq_a : mpz_abs_sub_return_wit_3_r_eq_a.
Axiom proof_of_mpz_abs_sub_return_wit_4_non_alias : mpz_abs_sub_return_wit_4_non_alias.
Axiom proof_of_mpz_abs_sub_return_wit_5_r_eq_a : mpz_abs_sub_return_wit_5_r_eq_a.
Axiom proof_of_mpz_abs_sub_return_wit_6_non_alias : mpz_abs_sub_return_wit_6_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_1_r_eq_a : mpz_abs_sub_partial_solve_wit_1_r_eq_a.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_2_non_alias : mpz_abs_sub_partial_solve_wit_2_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_3_non_alias_pure : mpz_abs_sub_partial_solve_wit_3_non_alias_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_3_non_alias : mpz_abs_sub_partial_solve_wit_3_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_4_r_eq_a : mpz_abs_sub_partial_solve_wit_4_r_eq_a.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_5_non_alias : mpz_abs_sub_partial_solve_wit_5_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_6_non_alias_pure : mpz_abs_sub_partial_solve_wit_6_non_alias_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_6_non_alias : mpz_abs_sub_partial_solve_wit_6_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_7_r_eq_a : mpz_abs_sub_partial_solve_wit_7_r_eq_a.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_8_non_alias_pure : mpz_abs_sub_partial_solve_wit_8_non_alias_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_8_non_alias : mpz_abs_sub_partial_solve_wit_8_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_9_r_eq_a : mpz_abs_sub_partial_solve_wit_9_r_eq_a.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_10_non_alias_pure : mpz_abs_sub_partial_solve_wit_10_non_alias_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_10_non_alias : mpz_abs_sub_partial_solve_wit_10_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_11_r_eq_a : mpz_abs_sub_partial_solve_wit_11_r_eq_a.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_12_non_alias_pure : mpz_abs_sub_partial_solve_wit_12_non_alias_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_12_non_alias : mpz_abs_sub_partial_solve_wit_12_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_13_r_eq_a : mpz_abs_sub_partial_solve_wit_13_r_eq_a.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_14_non_alias_pure : mpz_abs_sub_partial_solve_wit_14_non_alias_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_14_non_alias : mpz_abs_sub_partial_solve_wit_14_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_15_r_eq_a : mpz_abs_sub_partial_solve_wit_15_r_eq_a.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_16_non_alias_pure : mpz_abs_sub_partial_solve_wit_16_non_alias_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_16_non_alias : mpz_abs_sub_partial_solve_wit_16_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_17_r_eq_a : mpz_abs_sub_partial_solve_wit_17_r_eq_a.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_18_non_alias_pure : mpz_abs_sub_partial_solve_wit_18_non_alias_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_18_non_alias : mpz_abs_sub_partial_solve_wit_18_non_alias.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_19_r_eq_a : mpz_abs_sub_partial_solve_wit_19_r_eq_a.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_20_non_alias_pure : mpz_abs_sub_partial_solve_wit_20_non_alias_pure.
Axiom proof_of_mpz_abs_sub_partial_solve_wit_20_non_alias : mpz_abs_sub_partial_solve_wit_20_non_alias.

End VC_Correct.
