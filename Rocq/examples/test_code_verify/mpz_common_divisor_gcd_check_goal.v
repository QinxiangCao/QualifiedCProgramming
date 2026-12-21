From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import mpz_common_divisor_gcd_check_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.test_code_verify Require Import mpz_common_divisor_gcd_check_c_program_spec.
Import mpz_common_divisor_gcd_check_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.mpz_common_divisor_gcd_check_lib.
Local Open Scope sac_scope.

(*----- Function mpz_common_divisor_gcd_check -----*)

Definition mpz_common_divisor_gcd_check_safety_wit_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign D size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (retval <> 0)) (PreH4 : (Z.divide D A )) (PreH5 : (Z.divide D B )),
  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_common_divisor_gcd_check_safety_wit_2 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (limbs: Z) (capacity: Z) (g: Z) (g__mp_size: Z)  (PreH1 : (Z.divide D (Zgcd (A) (B)) )) (PreH2 : (0 <= capacity)) (PreH3 : (g__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> g__mp_size)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> limbs)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_common_divisor_gcd_check_safety_wit_3 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (limbs: Z) (capacity: Z) (g: Z) (g__mp_size: Z)  (PreH1 : (g__mp_size <> 0)) (PreH2 : (Z.divide D (Zgcd (A) (B)) )) (PreH3 : (0 <= capacity)) (PreH4 : (g__mp_size = 0)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> g__mp_size)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> limbs)
  **  ((( &( "ok" ) )) # Int  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
|--
  “ False ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_1 :=
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z)  (PreH1 : (retval = retval)) (PreH2 : (D <> 0)) (PreH3 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs (D)))) (PreH5 : (rv = 0)) (PreH6 : (size <> 0)) (PreH7 : (same_sign D size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval <> 0)) (PreH10 : (Z.divide D A )) (PreH11 : (Z.divide D B )),
  (store_Z retval rv )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  EX (limbs: Z)  (capacity: Z)  (g__mp_size: Z) ,
  “ (Z.divide D (Zgcd (A) (B)) ) ”
  &&  “ (0 <= capacity) ”
  &&  “ (g__mp_size = 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> g__mp_size)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> limbs)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
) \/
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = 0)) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (0 <= cap_2) ”
  &&  “ (Z.divide D ((qv * D ) + 0 ) ) ”
  &&  “ (size_2 = 0) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
).

Definition mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = 0)) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (0 <= cap_2) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_2 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = 0)) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (Z.divide D ((qv * D ) + 0 ) ) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_3 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = 0)) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (size_2 = 0) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_1_split_goal_spatial :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (rv = 0)) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_2 :=
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z)  (PreH1 : (retval = retval)) (PreH2 : (D <> 0)) (PreH3 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs (D)))) (PreH5 : (same_sign rv (Zgcd (A) (B)) )) (PreH6 : (size <> 0)) (PreH7 : (same_sign D size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval <> 0)) (PreH10 : (Z.divide D A )) (PreH11 : (Z.divide D B )),
  (store_Z retval rv )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  EX (limbs: Z)  (capacity: Z)  (g__mp_size: Z) ,
  “ (Z.divide D (Zgcd (A) (B)) ) ”
  &&  “ (0 <= capacity) ”
  &&  “ (g__mp_size = 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> g__mp_size)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> limbs)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
) \/
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)) )) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (0 <= cap_2) ”
  &&  “ (Z.divide D ((qv * D ) + rv ) ) ”
  &&  “ (size_2 = 0) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
).

Definition mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)) )) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (0 <= cap_2) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_2 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)) )) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (Z.divide D ((qv * D ) + rv ) ) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_3 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)) )) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (size_2 = 0) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_2_split_goal_spatial :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (size: Z) (cap: Z) (qv: Z) (rv: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (D <> 0)) (PreH4 : ((Zgcd (A) (B)) = ((qv * D ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (D)))) (PreH6 : (same_sign rv (Zgcd (A) (B)) )) (PreH7 : (size <> 0)) (PreH8 : (same_sign D size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval <> 0)) (PreH11 : (Z.divide D A )) (PreH12 : (Z.divide D B )),
  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (rv)) (Zabs (size_2)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap_2 )
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_3 :=
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 0)) (PreH2 : (same_sign D size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval <> 0)) (PreH5 : (Z.divide D A )) (PreH6 : (Z.divide D B )),
  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  EX (limbs: Z)  (capacity: Z)  (g__mp_size: Z) ,
  “ (Z.divide D (Zgcd (A) (B)) ) ”
  &&  “ (0 <= capacity) ”
  &&  “ (g__mp_size = 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> g__mp_size)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> limbs)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
) \/
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign (Zgcd (A) (B)) size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = 0)) (PreH4 : (same_sign D size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval <> 0)) (PreH7 : (Z.divide D A )) (PreH8 : (Z.divide D B )),
  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (0 <= cap_2) ”
  &&  “ (Z.divide D (Zgcd (A) (B)) ) ”
  &&  “ (size_2 = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_2 )
).

Definition mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign (Zgcd (A) (B)) size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = 0)) (PreH4 : (same_sign D size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval <> 0)) (PreH7 : (Z.divide D A )) (PreH8 : (Z.divide D B )),
  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (0 <= cap_2) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_2 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign (Zgcd (A) (B)) size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = 0)) (PreH4 : (same_sign D size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval <> 0)) (PreH7 : (Z.divide D A )) (PreH8 : (Z.divide D B )),
  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (Z.divide D (Zgcd (A) (B)) ) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_3 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign (Zgcd (A) (B)) size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = 0)) (PreH4 : (same_sign D size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval <> 0)) (PreH7 : (Z.divide D A )) (PreH8 : (Z.divide D B )),
  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (size_2 = 0) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_1_3_split_goal_spatial :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign (Zgcd (A) (B)) size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size = 0)) (PreH4 : (same_sign D size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval <> 0)) (PreH7 : (Z.divide D A )) (PreH8 : (Z.divide D B )),
  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Zgcd (A) (B)))) (Zabs (size_2)) )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 0 0 )
  **  (UIntArray.undef_seg ptr_2 0 cap_2 )
.

Definition mpz_common_divisor_gcd_check_entail_wit_2 :=
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (limbs: Z) (capacity: Z) (g: Z) (g__mp_size: Z)  (PreH1 : (g__mp_size = 0)) (PreH2 : (Z.divide D (Zgcd (A) (B)) )) (PreH3 : (0 <= capacity)) (PreH4 : (g__mp_size = 0)),
  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> g__mp_size)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> limbs)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
|--
  “ (1 = 1) ”
  &&  “ (Z.divide D (Zgcd (A) (B)) ) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (store_Z g 0 )
) \/
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (limbs: Z) (capacity: Z) (g__mp_size: Z)  (PreH1 : (g__mp_size = 0)) (PreH2 : (Z.divide D (Zgcd (A) (B)) )) (PreH3 : (0 <= capacity)) (PreH4 : (g__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
|--
  “ ((Zabs (0)) <= capacity) ”
  &&  “ (same_sign 0 0 ) ”
  &&  (UIntArray.undef_seg limbs (Zabs (g__mp_size)) capacity )
  **  (mpd_store_Z_compact UINT_MOD limbs (Zabs (0)) (Zabs (g__mp_size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
).

Definition mpz_common_divisor_gcd_check_entail_wit_2_split_goal_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (limbs: Z) (capacity: Z) (g__mp_size: Z)  (PreH1 : (g__mp_size = 0)) (PreH2 : (Z.divide D (Zgcd (A) (B)) )) (PreH3 : (0 <= capacity)) (PreH4 : (g__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
|--
  “ ((Zabs (0)) <= capacity) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_2_split_goal_2 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (limbs: Z) (capacity: Z) (g__mp_size: Z)  (PreH1 : (g__mp_size = 0)) (PreH2 : (Z.divide D (Zgcd (A) (B)) )) (PreH3 : (0 <= capacity)) (PreH4 : (g__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
|--
  “ (same_sign 0 0 ) ”
.

Definition mpz_common_divisor_gcd_check_entail_wit_2_split_goal_spatial :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (limbs: Z) (capacity: Z) (g__mp_size: Z)  (PreH1 : (g__mp_size = 0)) (PreH2 : (Z.divide D (Zgcd (A) (B)) )) (PreH3 : (0 <= capacity)) (PreH4 : (g__mp_size = 0)),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (mpd_store_Z_compact UINT_MOD limbs 0 0 )
  **  (UIntArray.undef_seg limbs 0 capacity )
|--
  (UIntArray.undef_seg limbs (Zabs (g__mp_size)) capacity )
  **  (mpd_store_Z_compact UINT_MOD limbs (Zabs (0)) (Zabs (g__mp_size)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_common_divisor_gcd_check_return_wit_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (ok: Z)  (PreH1 : (ok = 1)) (PreH2 : (Z.divide D (Zgcd (A) (B)) )),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (ok = 1) ”
  &&  “ (Z.divide D (Zgcd (A) (B)) ) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_common_divisor_gcd_check_partial_solve_wit_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z)  (PreH1 : (Z.divide D A )) (PreH2 : (Z.divide D B )),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_common_divisor_gcd_check_partial_solve_wit_2 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (Z.divide D A )) (PreH3 : (Z.divide D B )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (retval <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_common_divisor_gcd_check_partial_solve_wit_3 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (Z.divide D A )) (PreH3 : (Z.divide D B )),
  (store_Z retval 0 )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (retval <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  (store_Z retval 0 )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_common_divisor_gcd_check_partial_solve_wit_4 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (Z.divide D A )) (PreH3 : (Z.divide D B )),
  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign D size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_common_divisor_gcd_check_partial_solve_wit_5_pure :=
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 0)) (PreH2 : (same_sign D size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval <> 0)) (PreH5 : (Z.divide D A )) (PreH6 : (Z.divide D B )),
  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (D <> 0) ”
) \/
(
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (size <> 0)) (PreH6 : (same_sign D size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval <> 0)) (PreH9 : (Z.divide D A )) (PreH10 : (Z.divide D B )),
  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (D <> 0) ”
).

Definition mpz_common_divisor_gcd_check_partial_solve_wit_5_pure_split_goal_1 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (size <> 0)) (PreH6 : (same_sign D size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval <> 0)) (PreH9 : (Z.divide D A )) (PreH10 : (Z.divide D B )),
  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
  **  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "d" ) )) # Ptr  |-> d)
|--
  “ (D <> 0) ”
.

Definition mpz_common_divisor_gcd_check_partial_solve_wit_5_aux :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (retval: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 0)) (PreH2 : (same_sign D size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval <> 0)) (PreH5 : (Z.divide D A )) (PreH6 : (Z.divide D B )),
  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (D)) (Zabs (size)) )
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (d) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z a A )
  **  (store_Z b B )
|--
  “ (retval = retval) ”
  &&  “ (retval <> 0) ”
  &&  “ (D <> 0) ”
  &&  “ (size <> 0) ”
  &&  “ (same_sign D size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval <> 0) ”
  &&  “ (Z.divide D A ) ”
  &&  “ (Z.divide D B ) ”
  &&  (store_Z retval (Zgcd (A) (B)) )
  **  (store_Z d D )
  **  (store_Z a A )
  **  (store_Z b B )
.

Definition mpz_common_divisor_gcd_check_partial_solve_wit_5 := mpz_common_divisor_gcd_check_partial_solve_wit_5_pure -> mpz_common_divisor_gcd_check_partial_solve_wit_5_aux.

Definition mpz_common_divisor_gcd_check_partial_solve_wit_6 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (ok: Z) (g: Z)  (PreH1 : (ok = 1)) (PreH2 : (Z.divide D (Zgcd (A) (B)) )),
  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
  **  (store_Z g 0 )
|--
  “ (ok = 1) ”
  &&  “ (Z.divide D (Zgcd (A) (B)) ) ”
  &&  (store_Z g 0 )
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Definition mpz_common_divisor_gcd_check_partial_solve_wit_7 :=
forall (A: Z) (B: Z) (D: Z) (a: Z) (b: Z) (d: Z) (ok: Z) (g: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (ok = 1)) (PreH2 : (Z.divide D (Zgcd (A) (B)) )),
  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
|--
  “ (ok = 1) ”
  &&  “ (Z.divide D (Zgcd (A) (B)) ) ”
  &&  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a A )
  **  (store_Z b B )
  **  (store_Z d D )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_common_divisor_gcd_check_safety_wit_1 : mpz_common_divisor_gcd_check_safety_wit_1.
Axiom proof_of_mpz_common_divisor_gcd_check_safety_wit_2 : mpz_common_divisor_gcd_check_safety_wit_2.
Axiom proof_of_mpz_common_divisor_gcd_check_safety_wit_3 : mpz_common_divisor_gcd_check_safety_wit_3.
Axiom proof_of_mpz_common_divisor_gcd_check_entail_wit_1_1 : mpz_common_divisor_gcd_check_entail_wit_1_1.
Axiom proof_of_mpz_common_divisor_gcd_check_entail_wit_1_2 : mpz_common_divisor_gcd_check_entail_wit_1_2.
Axiom proof_of_mpz_common_divisor_gcd_check_entail_wit_1_3 : mpz_common_divisor_gcd_check_entail_wit_1_3.
Axiom proof_of_mpz_common_divisor_gcd_check_entail_wit_2 : mpz_common_divisor_gcd_check_entail_wit_2.
Axiom proof_of_mpz_common_divisor_gcd_check_return_wit_1 : mpz_common_divisor_gcd_check_return_wit_1.
Axiom proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_1 : mpz_common_divisor_gcd_check_partial_solve_wit_1.
Axiom proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_2 : mpz_common_divisor_gcd_check_partial_solve_wit_2.
Axiom proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_3 : mpz_common_divisor_gcd_check_partial_solve_wit_3.
Axiom proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_4 : mpz_common_divisor_gcd_check_partial_solve_wit_4.
Axiom proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_5_pure : mpz_common_divisor_gcd_check_partial_solve_wit_5_pure.
Axiom proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_5 : mpz_common_divisor_gcd_check_partial_solve_wit_5.
Axiom proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_6 : mpz_common_divisor_gcd_check_partial_solve_wit_6.
Axiom proof_of_mpz_common_divisor_gcd_check_partial_solve_wit_7 : mpz_common_divisor_gcd_check_partial_solve_wit_7.

End VC_Correct.
