From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import mpz_gcd_divides_check_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.test_code_verify Require Import mpz_gcd_divides_check_c_program_spec.
Import mpz_gcd_divides_check_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.mpz_gcd_divides_check_lib.
Local Open Scope sac_scope.

(*----- Function mpz_gcd_divides_check -----*)

Definition mpz_gcd_divides_check_safety_wit_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign (Zgcd (A) (B)) size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 A )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "rb" ) )) # Ptr  |-> retval_3)
  **  ((( &( "ra" ) )) # Ptr  |-> retval_2)
  **  ((( &( "c" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_divides_check_safety_wit_2 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (0 <= ca)) (PreH2 : (0 <= cb)) (PreH3 : (ra__mp_size = 0)) (PreH4 : (rb__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "ra" ) )) # Ptr  |-> ra)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((( &( "rb" ) )) # Ptr  |-> rb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_divides_check_safety_wit_3 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (ra__mp_size <> 0)) (PreH2 : (0 <= ca)) (PreH3 : (0 <= cb)) (PreH4 : (ra__mp_size = 0)) (PreH5 : (rb__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "ra" ) )) # Ptr  |-> ra)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((( &( "rb" ) )) # Ptr  |-> rb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ False ”
.

Definition mpz_gcd_divides_check_safety_wit_4 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (ra__mp_size = 0)) (PreH2 : (0 <= ca)) (PreH3 : (0 <= cb)) (PreH4 : (ra__mp_size = 0)) (PreH5 : (rb__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "ra" ) )) # Ptr  |-> ra)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((( &( "rb" ) )) # Ptr  |-> rb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_divides_check_safety_wit_5 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size <> 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "ra" ) )) # Ptr  |-> ra)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((( &( "rb" ) )) # Ptr  |-> rb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ False ”
.

Definition mpz_gcd_divides_check_safety_wit_6 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (0 <= ca)) (PreH2 : (0 <= cb)) (PreH3 : (ra__mp_size = 0)) (PreH4 : (rb__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "ra" ) )) # Ptr  |-> ra)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((( &( "rb" ) )) # Ptr  |-> rb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_divides_check_safety_wit_7 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (ra__mp_size <> 0)) (PreH2 : (0 <= ca)) (PreH3 : (0 <= cb)) (PreH4 : (ra__mp_size = 0)) (PreH5 : (rb__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "ra" ) )) # Ptr  |-> ra)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((( &( "rb" ) )) # Ptr  |-> rb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ False ”
.

Definition mpz_gcd_divides_check_safety_wit_8 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (ra__mp_size = 0)) (PreH2 : (0 <= ca)) (PreH3 : (0 <= cb)) (PreH4 : (ra__mp_size = 0)) (PreH5 : (rb__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "ra" ) )) # Ptr  |-> ra)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((( &( "rb" ) )) # Ptr  |-> rb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_divides_check_safety_wit_9 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size <> 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "ra" ) )) # Ptr  |-> ra)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((( &( "rb" ) )) # Ptr  |-> rb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "c" ) )) # Ptr  |-> c)
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ False ”
.

Definition mpz_gcd_divides_check_entail_wit_1 :=
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 0)) (PreH2 : (same_sign (Zgcd (A) (B)) size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 A )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  EX (pa: Z)  (pb: Z)  (ca: Z)  (cb: Z)  (ra__mp_size: Z)  (rb__mp_size: Z) ,
  “ (0 <= ca) ”
  &&  “ (0 <= cb) ”
  &&  “ (ra__mp_size = 0) ”
  &&  “ (rb__mp_size = 0) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
) \/
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (ptr_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign B size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = 0)) (PreH6 : (same_sign (Zgcd (A) (B)) size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)),
  (UIntArray.undef_seg ptr_3 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_3) ”
  &&  “ (0 <= cap_2) ”
  &&  “ (size_2 = 0) ”
  &&  “ (size_3 = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_3 0 0 )
  **  (UIntArray.undef_seg ptr_3 0 cap_3 )
).

Definition mpz_gcd_divides_check_entail_wit_1_split_goal_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (ptr_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign B size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = 0)) (PreH6 : (same_sign (Zgcd (A) (B)) size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)),
  (UIntArray.undef_seg ptr_3 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_3) ”
.

Definition mpz_gcd_divides_check_entail_wit_1_split_goal_2 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (ptr_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign B size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = 0)) (PreH6 : (same_sign (Zgcd (A) (B)) size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)),
  (UIntArray.undef_seg ptr_3 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_2) ”
.

Definition mpz_gcd_divides_check_entail_wit_1_split_goal_3 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (ptr_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign B size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = 0)) (PreH6 : (same_sign (Zgcd (A) (B)) size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)),
  (UIntArray.undef_seg ptr_3 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_2 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_1_split_goal_4 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (ptr_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign B size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = 0)) (PreH6 : (same_sign (Zgcd (A) (B)) size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)),
  (UIntArray.undef_seg ptr_3 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_3 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_1_split_goal_spatial :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (ptr_3: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign B size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign A size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : (size = 0)) (PreH6 : (same_sign (Zgcd (A) (B)) size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)),
  (UIntArray.undef_seg ptr_3 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_3 (Zabs (B)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (A)) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_3 0 0 )
  **  (UIntArray.undef_seg ptr_3 0 cap_3 )
.

Definition mpz_gcd_divides_check_entail_wit_2_1 :=
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z)  (PreH1 : (retval_3 = retval_3)) (PreH2 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH3 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH5 : (rv_2 = 0)) (PreH6 : ((Zgcd (A) (B)) <> 0)) (PreH7 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH8 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH9 : (rv = 0)) (PreH10 : (size <> 0)) (PreH11 : (same_sign (Zgcd (A) (B)) size )) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (retval_3 <> 0)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval <> 0)),
  (store_Z retval_3 rv_2 )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z retval_2 rv )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  EX (pa: Z)  (pb: Z)  (ca: Z)  (cb: Z)  (ra__mp_size: Z)  (rb__mp_size: Z) ,
  “ (0 <= ca) ”
  &&  “ (0 <= cb) ”
  &&  “ (ra__mp_size = 0) ”
  &&  “ (rb__mp_size = 0) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
) \/
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_2) ”
  &&  “ (0 <= cap_3) ”
  &&  “ (size_2 = 0) ”
  &&  “ (size_3 = 0) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
).

Definition mpz_gcd_divides_check_entail_wit_2_1_split_goal_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_2) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_1_split_goal_2 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_3) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_1_split_goal_3 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_2 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_1_split_goal_4 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_3 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_1_split_goal_spatial :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
.

Definition mpz_gcd_divides_check_entail_wit_2_2 :=
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z)  (PreH1 : (retval_3 = retval_3)) (PreH2 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH3 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH5 : (same_sign rv_2 B )) (PreH6 : ((Zgcd (A) (B)) <> 0)) (PreH7 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH8 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH9 : (rv = 0)) (PreH10 : (size <> 0)) (PreH11 : (same_sign (Zgcd (A) (B)) size )) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (retval_3 <> 0)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval <> 0)),
  (store_Z retval_3 rv_2 )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z retval_2 rv )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  EX (pa: Z)  (pb: Z)  (ca: Z)  (cb: Z)  (ra__mp_size: Z)  (rb__mp_size: Z) ,
  “ (0 <= ca) ”
  &&  “ (0 <= cb) ”
  &&  “ (ra__mp_size = 0) ”
  &&  “ (rb__mp_size = 0) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
) \/
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_2) ”
  &&  “ (0 <= cap_3) ”
  &&  “ (size_2 = 0) ”
  &&  “ (size_3 = 0) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
).

Definition mpz_gcd_divides_check_entail_wit_2_2_split_goal_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_2) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_2_split_goal_2 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_3) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_2_split_goal_3 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_2 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_2_split_goal_4 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_3 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_2_split_goal_spatial :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (rv = 0)) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
.

Definition mpz_gcd_divides_check_entail_wit_2_3 :=
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z)  (PreH1 : (retval_3 = retval_3)) (PreH2 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH3 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH5 : (rv_2 = 0)) (PreH6 : ((Zgcd (A) (B)) <> 0)) (PreH7 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH8 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH9 : (same_sign rv A )) (PreH10 : (size <> 0)) (PreH11 : (same_sign (Zgcd (A) (B)) size )) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (retval_3 <> 0)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval <> 0)),
  (store_Z retval_3 rv_2 )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z retval_2 rv )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  EX (pa: Z)  (pb: Z)  (ca: Z)  (cb: Z)  (ra__mp_size: Z)  (rb__mp_size: Z) ,
  “ (0 <= ca) ”
  &&  “ (0 <= cb) ”
  &&  “ (ra__mp_size = 0) ”
  &&  “ (rb__mp_size = 0) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
) \/
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_2) ”
  &&  “ (0 <= cap_3) ”
  &&  “ (size_2 = 0) ”
  &&  “ (size_3 = 0) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
).

Definition mpz_gcd_divides_check_entail_wit_2_3_split_goal_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_2) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_3_split_goal_2 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_3) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_3_split_goal_3 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_2 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_3_split_goal_4 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_3 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_3_split_goal_spatial :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (rv_2 = 0)) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
.

Definition mpz_gcd_divides_check_entail_wit_2_4 :=
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z)  (PreH1 : (retval_3 = retval_3)) (PreH2 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH3 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH4 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH5 : (same_sign rv_2 B )) (PreH6 : ((Zgcd (A) (B)) <> 0)) (PreH7 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH8 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH9 : (same_sign rv A )) (PreH10 : (size <> 0)) (PreH11 : (same_sign (Zgcd (A) (B)) size )) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (retval_3 <> 0)) (PreH14 : (retval_2 <> 0)) (PreH15 : (retval <> 0)),
  (store_Z retval_3 rv_2 )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z retval_2 rv )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  EX (pa: Z)  (pb: Z)  (ca: Z)  (cb: Z)  (ra__mp_size: Z)  (rb__mp_size: Z) ,
  “ (0 <= ca) ”
  &&  “ (0 <= cb) ”
  &&  “ (ra__mp_size = 0) ”
  &&  “ (rb__mp_size = 0) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
) \/
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_2) ”
  &&  “ (0 <= cap_3) ”
  &&  “ (size_2 = 0) ”
  &&  “ (size_3 = 0) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
).

Definition mpz_gcd_divides_check_entail_wit_2_4_split_goal_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_2) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_4_split_goal_2 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (0 <= cap_3) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_4_split_goal_3 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_2 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_4_split_goal_4 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (size_3 = 0) ”
.

Definition mpz_gcd_divides_check_entail_wit_2_4_split_goal_spatial :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (qv_2: Z) (rv_2: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (same_sign rv_2 size_2 )) (PreH4 : ((Zabs (size_2)) <= cap_2)) (PreH5 : ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0)) (PreH6 : (B = ((qv_2 * (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) ) + rv_2 ))) (PreH7 : ((Zabs (rv_2)) < (Zabs ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)))))) (PreH8 : (same_sign rv_2 B )) (PreH9 : ((Zgcd (A) (B)) <> 0)) (PreH10 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH11 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH12 : (same_sign rv A )) (PreH13 : (size <> 0)) (PreH14 : (same_sign (Zgcd (A) (B)) size )) (PreH15 : ((Zabs (size)) <= cap)) (PreH16 : (retval_3 <> 0)) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)),
  (UIntArray.undef_seg ptr_2 (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (rv)) (Zabs (size_3)) )
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv_2)) (Zabs (size_2)) )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
.

Definition mpz_gcd_divides_check_entail_wit_3_1 :=
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (1 = 1) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z ra 0 )
  **  (store_Z rb 0 )
  **  (store_Z c (Zgcd (A) (B)) )
) \/
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ ((Zabs (0)) <= ca) ”
  &&  “ (same_sign 0 0 ) ”
  &&  “ ((Zabs (0)) <= cb) ”
  &&  “ (same_sign 0 0 ) ”
  &&  (UIntArray.undef_seg pb (Zabs (rb__mp_size)) cb )
  **  (mpd_store_Z_compact UINT_MOD pb (Zabs (0)) (Zabs (rb__mp_size)) )
  **  (UIntArray.undef_seg pa (Zabs (ra__mp_size)) ca )
  **  (mpd_store_Z_compact UINT_MOD pa (Zabs (0)) (Zabs (ra__mp_size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
).

Definition mpz_gcd_divides_check_entail_wit_3_1_split_goal_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ ((Zabs (0)) <= ca) ”
.

Definition mpz_gcd_divides_check_entail_wit_3_1_split_goal_2 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (same_sign 0 0 ) ”
.

Definition mpz_gcd_divides_check_entail_wit_3_1_split_goal_3 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ ((Zabs (0)) <= cb) ”
.

Definition mpz_gcd_divides_check_entail_wit_3_1_split_goal_4 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (same_sign 0 0 ) ”
.

Definition mpz_gcd_divides_check_entail_wit_3_1_split_goal_spatial :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  (UIntArray.undef_seg pb (Zabs (rb__mp_size)) cb )
  **  (mpd_store_Z_compact UINT_MOD pb (Zabs (0)) (Zabs (rb__mp_size)) )
  **  (UIntArray.undef_seg pa (Zabs (ra__mp_size)) ca )
  **  (mpd_store_Z_compact UINT_MOD pa (Zabs (0)) (Zabs (ra__mp_size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
.

Definition mpz_gcd_divides_check_entail_wit_3_2 :=
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra: Z) (ra__mp_size: Z) (rb: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> ra__mp_size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> ca)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pa)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> rb__mp_size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cb)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> pb)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (1 = 1) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z ra 0 )
  **  (store_Z rb 0 )
  **  (store_Z c (Zgcd (A) (B)) )
) \/
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ ((Zabs (0)) <= ca) ”
  &&  “ (same_sign 0 0 ) ”
  &&  “ ((Zabs (0)) <= cb) ”
  &&  “ (same_sign 0 0 ) ”
  &&  (UIntArray.undef_seg pb (Zabs (rb__mp_size)) cb )
  **  (mpd_store_Z_compact UINT_MOD pb (Zabs (0)) (Zabs (rb__mp_size)) )
  **  (UIntArray.undef_seg pa (Zabs (ra__mp_size)) ca )
  **  (mpd_store_Z_compact UINT_MOD pa (Zabs (0)) (Zabs (ra__mp_size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
).

Definition mpz_gcd_divides_check_entail_wit_3_2_split_goal_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ ((Zabs (0)) <= ca) ”
.

Definition mpz_gcd_divides_check_entail_wit_3_2_split_goal_2 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (same_sign 0 0 ) ”
.

Definition mpz_gcd_divides_check_entail_wit_3_2_split_goal_3 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ ((Zabs (0)) <= cb) ”
.

Definition mpz_gcd_divides_check_entail_wit_3_2_split_goal_4 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  “ (same_sign 0 0 ) ”
.

Definition mpz_gcd_divides_check_entail_wit_3_2_split_goal_spatial :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (pa: Z) (pb: Z) (ca: Z) (cb: Z) (ra__mp_size: Z) (rb__mp_size: Z) (c: Z)  (PreH1 : (rb__mp_size = 0)) (PreH2 : (ra__mp_size = 0)) (PreH3 : (0 <= ca)) (PreH4 : (0 <= cb)) (PreH5 : (ra__mp_size = 0)) (PreH6 : (rb__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
  **  (mpd_store_Z_compact UINT_MOD pa 0 0 )
  **  (UIntArray.undef_seg pa 0 ca )
  **  (mpd_store_Z_compact UINT_MOD pb 0 0 )
  **  (UIntArray.undef_seg pb 0 cb )
|--
  (UIntArray.undef_seg pb (Zabs (rb__mp_size)) cb )
  **  (mpd_store_Z_compact UINT_MOD pb (Zabs (0)) (Zabs (rb__mp_size)) )
  **  (UIntArray.undef_seg pa (Zabs (ra__mp_size)) ca )
  **  (mpd_store_Z_compact UINT_MOD pa (Zabs (0)) (Zabs (ra__mp_size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
.

Definition mpz_gcd_divides_check_return_wit_1 :=
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (ok: Z)  (PreH1 : (ok = 1)),
  (store_Z a A )
  **  (store_Z b B )
|--
  “ (ok = 1) ”
  &&  “ (Z.divide (Zgcd (A) (B)) A ) ”
  &&  “ (Z.divide (Zgcd (A) (B)) B ) ”
  &&  (store_Z a A )
  **  (store_Z b B )
) \/
(
forall (A: Z) (B: Z) (ok: Z)  (PreH1 : (ok = 1)),
  TT && emp 
|--
  “ (Z.divide (Zgcd (A) (B)) B ) ”
  &&  “ (Z.divide (Zgcd (A) (B)) A ) ”
  &&  emp
).

Definition mpz_gcd_divides_check_return_wit_1_split_goal_1 :=
forall (A: Z) (B: Z) (ok: Z)  (PreH1 : (ok = 1)),
  (Z.divide (Zgcd (A) (B)) B )
.

Definition mpz_gcd_divides_check_return_wit_1_split_goal_2 :=
forall (A: Z) (B: Z) (ok: Z)  (PreH1 : (ok = 1)),
  (Z.divide (Zgcd (A) (B)) A )
.

Definition mpz_gcd_divides_check_partial_solve_wit_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) ,
  (store_Z a A )
  **  (store_Z b B )
|--
  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_2 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_3 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)),
  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_4 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)),
  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_5 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)),
  (store_Z retval 0 )
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_6 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_3) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_7 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)),
  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z a A )
  **  (store_Z retval_3 0 )
  **  (store_Z retval 0 )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_8 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)),
  (store_Z retval_2 A )
  **  (store_Z a A )
  **  (store_Z retval_3 0 )
  **  (store_Z retval 0 )
  **  (store_Z b B )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval_3 0 )
  **  (store_Z b B )
  **  (store_Z retval_2 A )
  **  (store_Z a A )
  **  (store_Z retval 0 )
.

Definition mpz_gcd_divides_check_partial_solve_wit_9 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)),
  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z retval_2 A )
  **  (store_Z a A )
  **  (store_Z retval 0 )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval 0 )
  **  (store_Z retval_2 A )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
.

Definition mpz_gcd_divides_check_partial_solve_wit_10 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)),
  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z retval_2 A )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign (Zgcd (A) (B)) size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 A )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
.

Definition mpz_gcd_divides_check_partial_solve_wit_11_pure :=
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 0)) (PreH2 : (same_sign (Zgcd (A) (B)) size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 A )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "rb" ) )) # Ptr  |-> retval_3)
  **  ((( &( "ra" ) )) # Ptr  |-> retval_2)
  **  ((( &( "c" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ ((Zgcd (A) (B)) <> 0) ”
) \/
(
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (size <> 0)) (PreH6 : (same_sign (Zgcd (A) (B)) size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 A )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "rb" ) )) # Ptr  |-> retval_3)
  **  ((( &( "ra" ) )) # Ptr  |-> retval_2)
  **  ((( &( "c" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ ((Zgcd (A) (B)) <> 0) ”
).

Definition mpz_gcd_divides_check_partial_solve_wit_11_pure_split_goal_1 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (size <> 0)) (PreH6 : (same_sign (Zgcd (A) (B)) size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 <> 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 A )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "rb" ) )) # Ptr  |-> retval_3)
  **  ((( &( "ra" ) )) # Ptr  |-> retval_2)
  **  ((( &( "c" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
|--
  “ ((Zgcd (A) (B)) <> 0) ”
.

Definition mpz_gcd_divides_check_partial_solve_wit_11_aux :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 0)) (PreH2 : (same_sign (Zgcd (A) (B)) size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_3 <> 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Zgcd (A) (B)))) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 A )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (retval_2 = retval_2) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ ((Zgcd (A) (B)) <> 0) ”
  &&  “ (size <> 0) ”
  &&  “ (same_sign (Zgcd (A) (B)) size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval_2 A )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
.

Definition mpz_gcd_divides_check_partial_solve_wit_11 := mpz_gcd_divides_check_partial_solve_wit_11_pure -> mpz_gcd_divides_check_partial_solve_wit_11_aux.

Definition mpz_gcd_divides_check_partial_solve_wit_12 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z)  (PreH1 : (retval_2 = retval_2)) (PreH2 : ((Zgcd (A) (B)) <> 0)) (PreH3 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH5 : (rv = 0)) (PreH6 : (size <> 0)) (PreH7 : (same_sign (Zgcd (A) (B)) size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)),
  (store_Z retval_2 rv )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (retval_3 = retval_3) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ ((Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) <> 0) ”
  &&  “ ((Zgcd (A) (B)) <> 0) ”
  &&  “ (A = ((qv * (Zgcd (A) (B)) ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs ((Zgcd (A) (B))))) ”
  &&  “ (rv = 0) ”
  &&  “ (size <> 0) ”
  &&  “ (same_sign (Zgcd (A) (B)) size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval_3 B )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + 0 )) (B)) )
  **  (store_Z retval_2 rv )
  **  (store_Z b B )
  **  (store_Z a A )
.

Definition mpz_gcd_divides_check_partial_solve_wit_13 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z)  (PreH1 : (retval_2 = retval_2)) (PreH2 : ((Zgcd (A) (B)) <> 0)) (PreH3 : (A = ((qv * (Zgcd (A) (B)) ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs ((Zgcd (A) (B)))))) (PreH5 : (same_sign rv A )) (PreH6 : (size <> 0)) (PreH7 : (same_sign (Zgcd (A) (B)) size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval_3 <> 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)),
  (store_Z retval_2 rv )
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z retval_3 B )
  **  (store_Z b B )
  **  (store_Z a A )
|--
  “ (retval_3 = retval_3) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ ((Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) <> 0) ”
  &&  “ ((Zgcd (A) (B)) <> 0) ”
  &&  “ (A = ((qv * (Zgcd (A) (B)) ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs ((Zgcd (A) (B))))) ”
  &&  “ (same_sign rv A ) ”
  &&  “ (size <> 0) ”
  &&  “ (same_sign (Zgcd (A) (B)) size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z retval_3 B )
  **  (store_Z retval (Zgcd (((qv * (Zgcd (A) (B)) ) + rv )) (B)) )
  **  (store_Z retval_2 rv )
  **  (store_Z b B )
  **  (store_Z a A )
.

Definition mpz_gcd_divides_check_partial_solve_wit_14 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (ok: Z) (ra: Z) (rb: Z) (c: Z)  (PreH1 : (ok = 1)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z ra 0 )
  **  (store_Z rb 0 )
  **  (store_Z c (Zgcd (A) (B)) )
|--
  “ (ok = 1) ”
  &&  (store_Z rb 0 )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z ra 0 )
  **  (store_Z c (Zgcd (A) (B)) )
.

Definition mpz_gcd_divides_check_partial_solve_wit_15 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (ok: Z) (ra: Z) (rb: Z) (c: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (ok = 1)),
  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z ra 0 )
  **  (store_Z c (Zgcd (A) (B)) )
|--
  “ (ok = 1) ”
  &&  (store_Z ra 0 )
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
.

Definition mpz_gcd_divides_check_partial_solve_wit_16 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (ok: Z) (ra: Z) (rb: Z) (c: Z) (size: Z) (cap: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z)  (PreH1 : (ok = 1)),
  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z c (Zgcd (A) (B)) )
|--
  “ (ok = 1) ”
  &&  (store_Z c (Zgcd (A) (B)) )
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_17 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (ok: Z) (ra: Z) (rb: Z) (c: Z) (size: Z) (cap: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z) (size_3: Z) (cap_3: Z) (ptr_3: Z)  (PreH1 : (ok = 1)),
  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_3)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (ok = 1) ”
  &&  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (rb) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_3)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_18 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (ok: Z) (ra: Z) (c: Z) (size: Z) (cap: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z)  (PreH1 : (ok = 1)),
  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (ok = 1) ”
  &&  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (ra) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_gcd_divides_check_partial_solve_wit_19 :=
forall (A: Z) (B: Z) (a: Z) (b: Z) (ok: Z) (c: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (ok = 1)),
  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (ok = 1) ”
  &&  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (c) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_gcd_divides_check_safety_wit_1 : mpz_gcd_divides_check_safety_wit_1.
Axiom proof_of_mpz_gcd_divides_check_safety_wit_2 : mpz_gcd_divides_check_safety_wit_2.
Axiom proof_of_mpz_gcd_divides_check_safety_wit_3 : mpz_gcd_divides_check_safety_wit_3.
Axiom proof_of_mpz_gcd_divides_check_safety_wit_4 : mpz_gcd_divides_check_safety_wit_4.
Axiom proof_of_mpz_gcd_divides_check_safety_wit_5 : mpz_gcd_divides_check_safety_wit_5.
Axiom proof_of_mpz_gcd_divides_check_safety_wit_6 : mpz_gcd_divides_check_safety_wit_6.
Axiom proof_of_mpz_gcd_divides_check_safety_wit_7 : mpz_gcd_divides_check_safety_wit_7.
Axiom proof_of_mpz_gcd_divides_check_safety_wit_8 : mpz_gcd_divides_check_safety_wit_8.
Axiom proof_of_mpz_gcd_divides_check_safety_wit_9 : mpz_gcd_divides_check_safety_wit_9.
Axiom proof_of_mpz_gcd_divides_check_entail_wit_1 : mpz_gcd_divides_check_entail_wit_1.
Axiom proof_of_mpz_gcd_divides_check_entail_wit_2_1 : mpz_gcd_divides_check_entail_wit_2_1.
Axiom proof_of_mpz_gcd_divides_check_entail_wit_2_2 : mpz_gcd_divides_check_entail_wit_2_2.
Axiom proof_of_mpz_gcd_divides_check_entail_wit_2_3 : mpz_gcd_divides_check_entail_wit_2_3.
Axiom proof_of_mpz_gcd_divides_check_entail_wit_2_4 : mpz_gcd_divides_check_entail_wit_2_4.
Axiom proof_of_mpz_gcd_divides_check_entail_wit_3_1 : mpz_gcd_divides_check_entail_wit_3_1.
Axiom proof_of_mpz_gcd_divides_check_entail_wit_3_2 : mpz_gcd_divides_check_entail_wit_3_2.
Axiom proof_of_mpz_gcd_divides_check_return_wit_1 : mpz_gcd_divides_check_return_wit_1.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_1 : mpz_gcd_divides_check_partial_solve_wit_1.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_2 : mpz_gcd_divides_check_partial_solve_wit_2.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_3 : mpz_gcd_divides_check_partial_solve_wit_3.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_4 : mpz_gcd_divides_check_partial_solve_wit_4.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_5 : mpz_gcd_divides_check_partial_solve_wit_5.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_6 : mpz_gcd_divides_check_partial_solve_wit_6.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_7 : mpz_gcd_divides_check_partial_solve_wit_7.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_8 : mpz_gcd_divides_check_partial_solve_wit_8.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_9 : mpz_gcd_divides_check_partial_solve_wit_9.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_10 : mpz_gcd_divides_check_partial_solve_wit_10.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_11_pure : mpz_gcd_divides_check_partial_solve_wit_11_pure.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_11 : mpz_gcd_divides_check_partial_solve_wit_11.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_12 : mpz_gcd_divides_check_partial_solve_wit_12.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_13 : mpz_gcd_divides_check_partial_solve_wit_13.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_14 : mpz_gcd_divides_check_partial_solve_wit_14.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_15 : mpz_gcd_divides_check_partial_solve_wit_15.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_16 : mpz_gcd_divides_check_partial_solve_wit_16.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_17 : mpz_gcd_divides_check_partial_solve_wit_17.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_18 : mpz_gcd_divides_check_partial_solve_wit_18.
Axiom proof_of_mpz_gcd_divides_check_partial_solve_wit_19 : mpz_gcd_divides_check_partial_solve_wit_19.

End VC_Correct.
