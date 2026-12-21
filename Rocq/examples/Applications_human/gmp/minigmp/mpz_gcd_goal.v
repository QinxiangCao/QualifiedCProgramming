From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_gcd_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_r_read0_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_r_read0_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_gcd_c_program_spec.
Import mpz_gcd_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_gcd -----*)

Definition mpz_gcd_safety_wit_1 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign zu size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "gz" ) )) # UInt64  |->_)
  **  ((( &( "vz" ) )) # UInt64  |->_)
  **  ((( &( "uz" ) )) # UInt64  |->_)
  **  ((( &( "tv" ) )) # Ptr  |->_)
  **  ((( &( "tu" ) )) # Ptr  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  (store_Z g old )
  **  (store_Z v zv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_2 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (size <> 0)) (PreH4 : (same_sign zu size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (zv)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "gz" ) )) # UInt64  |->_)
  **  ((( &( "vz" ) )) # UInt64  |->_)
  **  ((( &( "uz" ) )) # UInt64  |->_)
  **  ((( &( "tv" ) )) # Ptr  |->_)
  **  ((( &( "tu" ) )) # Ptr  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  (store_Z g old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_3 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH4 : (size < size_2)) (PreH5 : (same_sign odd_2 size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign odd size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval_3 < retval_4)) (PreH10 : (0 <= retval_4)) (PreH11 : (odd_2 > 0)) (PreH12 : ((odd_2 % ( 2 ) ) = 1)) (PreH13 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH14 : (0 <= retval_3)) (PreH15 : (odd > 0)) (PreH16 : ((odd % ( 2 ) ) = 1)) (PreH17 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH18 : (retval_2 <> 0)) (PreH19 : (retval <> 0)) (PreH20 : ((Zabs (zu)) > 0)) (PreH21 : ((Zabs (zv)) > 0)) (PreH22 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> retval)
  **  ((( &( "tv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "uz" ) )) # UInt64  |-> retval_3)
  **  ((( &( "vz" ) )) # UInt64  |-> retval_4)
  **  ((( &( "gz" ) )) # UInt64  |-> retval_3)
  **  (store_Z g old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_4 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH4 : (size < size_2)) (PreH5 : (same_sign odd_2 size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign odd size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval_3 >= retval_4)) (PreH10 : (0 <= retval_4)) (PreH11 : (odd_2 > 0)) (PreH12 : ((odd_2 % ( 2 ) ) = 1)) (PreH13 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH14 : (0 <= retval_3)) (PreH15 : (odd > 0)) (PreH16 : ((odd % ( 2 ) ) = 1)) (PreH17 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH18 : (retval_2 <> 0)) (PreH19 : (retval <> 0)) (PreH20 : ((Zabs (zu)) > 0)) (PreH21 : ((Zabs (zv)) > 0)) (PreH22 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> retval)
  **  ((( &( "tv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "uz" ) )) # UInt64  |-> retval_3)
  **  ((( &( "vz" ) )) # UInt64  |-> retval_4)
  **  ((( &( "gz" ) )) # UInt64  |-> retval_4)
  **  (store_Z g old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_5 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH4 : (size >= size_2)) (PreH5 : (same_sign odd_2 size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign odd size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval_3 < retval_4)) (PreH10 : (0 <= retval_4)) (PreH11 : (odd_2 > 0)) (PreH12 : ((odd_2 % ( 2 ) ) = 1)) (PreH13 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH14 : (0 <= retval_3)) (PreH15 : (odd > 0)) (PreH16 : ((odd % ( 2 ) ) = 1)) (PreH17 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH18 : (retval_2 <> 0)) (PreH19 : (retval <> 0)) (PreH20 : ((Zabs (zu)) > 0)) (PreH21 : ((Zabs (zv)) > 0)) (PreH22 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> retval)
  **  ((( &( "tv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "uz" ) )) # UInt64  |-> retval_3)
  **  ((( &( "vz" ) )) # UInt64  |-> retval_4)
  **  ((( &( "gz" ) )) # UInt64  |-> retval_3)
  **  (store_Z g old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_6 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (same_sign rv size_3 )) (PreH2 : ((Zabs (size_3)) <= cap_3)) (PreH3 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH4 : (size >= size_2)) (PreH5 : (same_sign odd_2 size_2 )) (PreH6 : ((Zabs (size_2)) <= cap_2)) (PreH7 : (same_sign odd size )) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (retval_3 >= retval_4)) (PreH10 : (0 <= retval_4)) (PreH11 : (odd_2 > 0)) (PreH12 : ((odd_2 % ( 2 ) ) = 1)) (PreH13 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH14 : (0 <= retval_3)) (PreH15 : (odd > 0)) (PreH16 : ((odd % ( 2 ) ) = 1)) (PreH17 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH18 : (retval_2 <> 0)) (PreH19 : (retval <> 0)) (PreH20 : ((Zabs (zu)) > 0)) (PreH21 : ((Zabs (zv)) > 0)) (PreH22 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> retval)
  **  ((( &( "tv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "uz" ) )) # UInt64  |-> retval_3)
  **  ((( &( "vz" ) )) # UInt64  |-> retval_4)
  **  ((( &( "gz" ) )) # UInt64  |-> retval_4)
  **  (store_Z g old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_7 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (tu_v > 0)) (PreH5 : (tv_v > 0)) (PreH6 : ((tv_v % ( 2 ) ) = 1)) (PreH7 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH8 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z tu tu_v )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_gcd_safety_wit_8 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (odd < tv_v)) (PreH2 : (retval_2 = (-1))) (PreH3 : (0 <= retval)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (tu <> 0)) (PreH8 : (tv <> 0)) (PreH9 : (gz_v >= 0)) (PreH10 : (tu_v > 0)) (PreH11 : (tv_v > 0)) (PreH12 : ((tv_v % ( 2 ) ) = 1)) (PreH13 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH14 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_9 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (odd = tv_v)) (PreH2 : (retval_2 = 0)) (PreH3 : (0 <= retval)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (tu <> 0)) (PreH8 : (tv <> 0)) (PreH9 : (gz_v >= 0)) (PreH10 : (tu_v > 0)) (PreH11 : (tv_v > 0)) (PreH12 : ((tv_v % ( 2 ) ) = 1)) (PreH13 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH14 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_10 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (odd > tv_v)) (PreH2 : (retval_2 = 1)) (PreH3 : (0 <= retval)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (tu <> 0)) (PreH8 : (tv <> 0)) (PreH9 : (gz_v >= 0)) (PreH10 : (tu_v > 0)) (PreH11 : (tv_v > 0)) (PreH12 : ((tv_v % ( 2 ) ) = 1)) (PreH13 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH14 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_11 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (odd < tv_v)) (PreH3 : (retval_2 = (-1))) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ False ”
.

Definition mpz_gcd_safety_wit_12 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (odd = tv_v)) (PreH3 : (retval_2 = 0)) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ False ”
.

Definition mpz_gcd_safety_wit_13 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (odd > tv_v)) (PreH3 : (retval_2 = 1)) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ False ”
.

Definition mpz_gcd_safety_wit_14 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (odd < tv_v)) (PreH3 : (retval_2 = (-1))) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_15 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (odd > tv_v)) (PreH3 : (retval_2 = 1)) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_16 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 >= 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (odd < tv_v)) (PreH4 : (retval_2 = (-1))) (PreH5 : (0 <= retval)) (PreH6 : (odd > 0)) (PreH7 : ((odd % ( 2 ) ) = 1)) (PreH8 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH9 : (tu <> 0)) (PreH10 : (tv <> 0)) (PreH11 : (gz_v >= 0)) (PreH12 : (tu_v > 0)) (PreH13 : (tv_v > 0)) (PreH14 : ((tv_v % ( 2 ) ) = 1)) (PreH15 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH16 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ False ”
.

Definition mpz_gcd_safety_wit_17 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 < 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (odd > tv_v)) (PreH4 : (retval_2 = 1)) (PreH5 : (0 <= retval)) (PreH6 : (odd > 0)) (PreH7 : ((odd % ( 2 ) ) = 1)) (PreH8 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH9 : (tu <> 0)) (PreH10 : (tv <> 0)) (PreH11 : (gz_v >= 0)) (PreH12 : (tu_v > 0)) (PreH13 : (tv_v > 0)) (PreH14 : ((tv_v % ( 2 ) ) = 1)) (PreH15 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH16 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ False ”
.

Definition mpz_gcd_safety_wit_18 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign odd size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (retval_2 < 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (odd < tv_v)) (PreH6 : (retval_2 = (-1))) (PreH7 : (0 <= retval)) (PreH8 : (odd > 0)) (PreH9 : ((odd % ( 2 ) ) = 1)) (PreH10 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH11 : (tu <> 0)) (PreH12 : (tv <> 0)) (PreH13 : (gz_v >= 0)) (PreH14 : (tu_v > 0)) (PreH15 : (tv_v > 0)) (PreH16 : ((tv_v % ( 2 ) ) = 1)) (PreH17 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH18 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z tu tv_v )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_gcd_safety_wit_19 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign tv_v size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (retval_2 >= 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (odd > tv_v)) (PreH6 : (retval_2 = 1)) (PreH7 : (0 <= retval)) (PreH8 : (odd > 0)) (PreH9 : ((odd % ( 2 ) ) = 1)) (PreH10 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH11 : (tu <> 0)) (PreH12 : (tv <> 0)) (PreH13 : (gz_v >= 0)) (PreH14 : (tu_v > 0)) (PreH15 : (tv_v > 0)) (PreH16 : ((tv_v % ( 2 ) ) = 1)) (PreH17 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH18 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tv_v)) (Zabs (size)) )
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z tu odd )
  **  ((( &( "c" ) )) # Int  |-> retval_2)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_gcd_safety_wit_20 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (cval: Z) (qv: Z) (rv: Z) (gptr: Z) (gsize: Z) (gcap: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (mpz_div_qr_math 2 tu_v tv_v qv rv )) (PreH4 : (gz_v >= 0)) (PreH5 : (tu_v > 0)) (PreH6 : (tv_v > 0)) (PreH7 : (tv_v <= UINT_MAX)) (PreH8 : ((tv_v % ( 2 ) ) = 1)) (PreH9 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH10 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))) (PreH11 : (gcap >= 0)) (PreH12 : (gcap <= INT_MAX)) (PreH13 : ((Zabs (gsize)) <= gcap)) (PreH14 : (same_sign old gsize )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> gcap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> gptr)
  **  (store_Z_read0 tu rv )
  **  (store_Z tv tv_v )
  **  ((( &( "gp" ) )) # Ptr  |->_)
  **  (mpd_store_Z_compact UINT_MOD gptr (Zabs (old)) (Zabs (gsize)) )
  **  (UIntArray.undef_seg gptr (Zabs (gsize)) gcap )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_gcd_safety_wit_21 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gp = g__mp_d)) (PreH4 : (gz_v >= 0)) (PreH5 : (tv_val > 0)) (PreH6 : (vsize = 1)) (PreH7 : (gcap >= 0)) (PreH8 : (gcap <= INT_MAX)) (PreH9 : ((Zabs (gsize)) <= gcap)) (PreH10 : (same_sign old gsize )) (PreH11 : (0 <= rem)) (PreH12 : (rem <= UINT_MAX)) (PreH13 : (0 <= tv_val)) (PreH14 : (tv_val <= UINT_MAX)) (PreH15 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH16 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH17 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH18 : (((@Zlength Z) (vdata)) = 1)) (PreH19 : ((last (tdata) (1)) >= 1)) (PreH20 : (list_within_bound UINT_MOD tdata )) (PreH21 : (list_within_bound UINT_MOD vdata )) (PreH22 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH23 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH24 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH25 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH26 : (g__mp_alloc = (Z.max (1) (gcap)))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_22 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gp = g__mp_d)) (PreH4 : (gz_v >= 0)) (PreH5 : (tv_val > 0)) (PreH6 : (vsize = 1)) (PreH7 : (gcap >= 0)) (PreH8 : (gcap <= INT_MAX)) (PreH9 : ((Zabs (gsize)) <= gcap)) (PreH10 : (same_sign old gsize )) (PreH11 : (0 <= rem)) (PreH12 : (rem <= UINT_MAX)) (PreH13 : (0 <= tv_val)) (PreH14 : (tv_val <= UINT_MAX)) (PreH15 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH16 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH17 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH18 : (((@Zlength Z) (vdata)) = 1)) (PreH19 : ((last (tdata) (1)) >= 1)) (PreH20 : (list_within_bound UINT_MOD tdata )) (PreH21 : (list_within_bound UINT_MOD vdata )) (PreH22 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH23 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH24 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH25 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH26 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_safety_wit_23 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z) (retval: Z)  (PreH1 : (retval = (Zgcd ((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0)) ((Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0))))) (PreH2 : (tu <> 0)) (PreH3 : (tv <> 0)) (PreH4 : (gp = g__mp_d)) (PreH5 : (gz_v >= 0)) (PreH6 : (tv_val > 0)) (PreH7 : (vsize = 1)) (PreH8 : (gcap >= 0)) (PreH9 : (gcap <= INT_MAX)) (PreH10 : ((Zabs (gsize)) <= gcap)) (PreH11 : (same_sign old gsize )) (PreH12 : (0 <= rem)) (PreH13 : (rem <= UINT_MAX)) (PreH14 : (0 <= tv_val)) (PreH15 : (tv_val <= UINT_MAX)) (PreH16 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH17 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH18 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH19 : (((@Zlength Z) (vdata)) = 1)) (PreH20 : ((last (tdata) (1)) >= 1)) (PreH21 : (list_within_bound UINT_MOD tdata )) (PreH22 : (list_within_bound UINT_MOD vdata )) (PreH23 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH24 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH25 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH26 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH27 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |-> retval)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_gcd_entail_wit_1 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size_2 <> 0)) (PreH2 : (same_sign zv size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (size <> 0)) (PreH5 : (same_sign zu size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (zv)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z g old )
|--
  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (zu: Z) (zv: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size_2 <> 0)) (PreH2 : (same_sign zv size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (size <> 0)) (PreH5 : (same_sign zu size )) (PreH6 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  emp
).

Definition mpz_gcd_entail_wit_1_split_goal_1 :=
forall (zu: Z) (zv: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size_2 <> 0)) (PreH2 : (same_sign zv size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (size <> 0)) (PreH5 : (same_sign zu size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpz_one_limb_headroom (Zgcd (zu) (zv)) )
.

Definition mpz_gcd_entail_wit_1_split_goal_2 :=
forall (zu: Z) (zv: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size_2 <> 0)) (PreH2 : (same_sign zv size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (size <> 0)) (PreH5 : (same_sign zu size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((Zabs (zv)) > 0)
.

Definition mpz_gcd_entail_wit_1_split_goal_3 :=
forall (zu: Z) (zv: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size_2 <> 0)) (PreH2 : (same_sign zv size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (size <> 0)) (PreH5 : (same_sign zu size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((Zabs (zu)) > 0)
.

Definition mpz_gcd_entail_wit_2_1 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 <> 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (tu_v: Z)  (tv_v: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) retval_3 ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (retval_3)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z retval tu_v )
  **  (store_Z retval_2 tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 <> 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (tu_v: Z)  (tv_v: Z) ,
  “ (same_sign tu_v size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) retval_3 ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (retval_3)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tu_v)) (Zabs (size_3)) )
  **  (store_Z retval_2 tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_2_2 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 <> 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (tu_v: Z)  (tv_v: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_4 >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) retval_4 ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (retval_4)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z retval tu_v )
  **  (store_Z retval_2 tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 <> 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (tu_v: Z)  (tv_v: Z) ,
  “ (same_sign tu_v size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_4 >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) retval_4 ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (retval_4)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tu_v)) (Zabs (size_3)) )
  **  (store_Z retval_2 tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_2_3 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 <> 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (tu_v: Z)  (tv_v: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) retval_3 ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (retval_3)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z retval tu_v )
  **  (store_Z retval_2 tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 <> 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (tu_v: Z)  (tv_v: Z) ,
  “ (same_sign tu_v size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) retval_3 ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (retval_3)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tu_v)) (Zabs (size_3)) )
  **  (store_Z retval_2 tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_2_4 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 <> 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (tu_v: Z)  (tv_v: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_4 >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) retval_4 ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (retval_4)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z retval tu_v )
  **  (store_Z retval_2 tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 <> 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (tu_v: Z)  (tv_v: Z) ,
  “ (same_sign tu_v size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_4 >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) retval_4 ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (retval_4)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tu_v)) (Zabs (size_3)) )
  **  (store_Z retval_2 tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_3 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (tu_v > 0)) (PreH5 : (tv_v > 0)) (PreH6 : ((tv_v % ( 2 ) ) = 1)) (PreH7 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH8 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu tu_v )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (tu_v_2: Z)  (tv_v_2: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v_2 > 0) ”
  &&  “ (tv_v_2 > 0) ”
  &&  “ ((tv_v_2 % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v_2) (tv_v_2)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v_2) (tv_v_2)) )) ”
  &&  (store_Z tu tu_v_2 )
  **  (store_Z tv tv_v_2 )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_entail_wit_4_1 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z tu tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (tu_v_2: Z)  (tv_v_2: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v_2 > 0) ”
  &&  “ (tv_v_2 > 0) ”
  &&  “ (tv_v_2 <= UINT_MAX) ”
  &&  “ ((tv_v_2 % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v_2) (tv_v_2)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v_2) (tv_v_2)) )) ”
  &&  (store_Z tu tu_v_2 )
  **  (store_Z tv tv_v_2 )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  TT && emp 
|--
  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tv_v) (odd)) )) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tv_v) (odd)) gz_v ) ”
  &&  “ (odd <= UINT_MAX) ”
  &&  emp
).

Definition mpz_gcd_entail_wit_4_1_split_goal_1 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tv_v) (odd)) ))
.

Definition mpz_gcd_entail_wit_4_1_split_goal_2 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (mpz_mul_2exp_fits (Zgcd (tv_v) (odd)) gz_v )
.

Definition mpz_gcd_entail_wit_4_1_split_goal_3 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (odd <= UINT_MAX)
.

Definition mpz_gcd_entail_wit_4_2 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tv_v)) (Zabs (size)) )
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z tu odd )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (tu_v_2: Z)  (tv_v_2: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v_2 > 0) ”
  &&  “ (tv_v_2 > 0) ”
  &&  “ (tv_v_2 <= UINT_MAX) ”
  &&  “ ((tv_v_2 % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v_2) (tv_v_2)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v_2) (tv_v_2)) )) ”
  &&  (store_Z tu tu_v_2 )
  **  (store_Z tv tv_v_2 )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  TT && emp 
|--
  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (odd) (tv_v)) )) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (odd) (tv_v)) gz_v ) ”
  &&  “ (tv_v <= UINT_MAX) ”
  &&  emp
).

Definition mpz_gcd_entail_wit_4_2_split_goal_1 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (odd) (tv_v)) ))
.

Definition mpz_gcd_entail_wit_4_2_split_goal_2 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (mpz_mul_2exp_fits (Zgcd (odd) (tv_v)) gz_v )
.

Definition mpz_gcd_entail_wit_4_2_split_goal_3 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size = 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (tv_v <= UINT_MAX)
.

Definition mpz_gcd_entail_wit_5 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (qv: Z) (rv: Z)  (PreH1 : (tu = tu)) (PreH2 : (mpz_div_qr_math 2 tu_v tv_v qv rv )) (PreH3 : (tu <> 0)) (PreH4 : (tv <> 0)) (PreH5 : (gz_v >= 0)) (PreH6 : (tu_v > 0)) (PreH7 : (tv_v > 0)) (PreH8 : (tv_v <= UINT_MAX)) (PreH9 : ((tv_v % ( 2 ) ) = 1)) (PreH10 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH11 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z_read0 tu rv )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (tu_v_2: Z)  (tv_v_2: Z)  (qv_2: Z)  (rv_2: Z)  (gptr: Z)  (gsize: Z)  (gcap: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (mpz_div_qr_math 2 tu_v_2 tv_v_2 qv_2 rv_2 ) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v_2 > 0) ”
  &&  “ (tv_v_2 > 0) ”
  &&  “ (tv_v_2 <= UINT_MAX) ”
  &&  “ ((tv_v_2 % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v_2) (tv_v_2)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v_2) (tv_v_2)) )) ”
  &&  “ (gcap >= 0) ”
  &&  “ (gcap <= INT_MAX) ”
  &&  “ ((Zabs (gsize)) <= gcap) ”
  &&  “ (same_sign old gsize ) ”
  &&  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> gcap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> gptr)
  **  (store_Z_read0 tu rv_2 )
  **  (store_Z tv tv_v_2 )
  **  (mpd_store_Z_compact UINT_MOD gptr (Zabs (old)) (Zabs (gsize)) )
  **  (UIntArray.undef_seg gptr (Zabs (gsize)) gcap )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (qv: Z) (rv: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign old size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (mpz_div_qr_math 2 tu_v tv_v qv rv )) (PreH4 : (tu <> 0)) (PreH5 : (tv <> 0)) (PreH6 : (gz_v >= 0)) (PreH7 : (tu_v > 0)) (PreH8 : (tv_v > 0)) (PreH9 : (tv_v <= UINT_MAX)) (PreH10 : ((tv_v % ( 2 ) ) = 1)) (PreH11 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH12 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  TT && emp 
|--
  EX (tu_v_2: Z)  (qv_2: Z) ,
  “ (mpz_div_qr_math 2 tu_v_2 tv_v qv_2 rv ) ”
  &&  “ (tu_v_2 > 0) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v_2) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v_2) (tv_v)) )) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  emp
).

Definition mpz_gcd_entail_wit_6 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (qv: Z) (rv: Z) (gsize: Z) (gcap: Z) (tu: Z) (tv: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign old gsize )) (PreH2 : (z__mp_alloc = (Z.max (1) (gcap)))) (PreH3 : (tu <> 0)) (PreH4 : (tv <> 0)) (PreH5 : (mpz_div_qr_math 2 tu_v tv_v qv rv )) (PreH6 : (gz_v >= 0)) (PreH7 : (tu_v > 0)) (PreH8 : (tv_v > 0)) (PreH9 : (tv_v <= UINT_MAX)) (PreH10 : ((tv_v % ( 2 ) ) = 1)) (PreH11 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH12 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))) (PreH13 : (gcap >= 0)) (PreH14 : (gcap <= INT_MAX)) (PreH15 : ((Zabs (gsize)) <= gcap)) (PreH16 : (same_sign old gsize )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (old)) (Zabs (gsize)) )
  **  (UIntArray.undef_seg retval (Zabs (gsize)) (Z.max (1) (gcap)) )
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  (store_Z_read0 tu rv )
  **  (store_Z tv tv_v )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (rem: Z)  (tv_val: Z)  (tptr: Z)  (tsize: Z)  (tcap: Z)  (tdata: (@list Z))  (vptr: Z)  (vsize: Z)  (vcap: Z)  (vdata: (@list Z))  (gsize_2: Z)  (gcap_2: Z)  (g__mp_d: Z)  (g__mp_alloc: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (retval = g__mp_d) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tv_val > 0) ”
  &&  “ (vsize = 1) ”
  &&  “ (gcap_2 >= 0) ”
  &&  “ (gcap_2 <= INT_MAX) ”
  &&  “ ((Zabs (gsize_2)) <= gcap_2) ”
  &&  “ (same_sign old gsize_2 ) ”
  &&  “ (0 <= rem) ”
  &&  “ (rem <= UINT_MAX) ”
  &&  “ (0 <= tv_val) ”
  &&  “ (tv_val <= UINT_MAX) ”
  &&  “ (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem) ”
  &&  “ (((@Znth Z) (0) (vdata) (0)) = tv_val) ”
  &&  “ (((@Zlength Z) (tdata)) = (Zabs (tsize))) ”
  &&  “ (((@Zlength Z) (vdata)) = 1) ”
  &&  “ ((last (tdata) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD tdata ) ”
  &&  “ (list_within_bound UINT_MOD vdata ) ”
  &&  “ ((list_to_Z (UINT_MOD) (tdata)) = rem) ”
  &&  “ ((list_to_Z (UINT_MOD) (vdata)) = tv_val) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) )) ”
  &&  “ (g__mp_alloc = (Z.max (1) (gcap_2))) ”
  &&  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize_2)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.full tptr (Zmax ((Zabs (tsize))) (1)) (mpd_read0_data (tdata)) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.full vptr 1 vdata )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  (mpd_store_Z_compact UINT_MOD retval (Zabs (old)) (Zabs (gsize_2)) )
  **  (UIntArray.undef_seg retval (Zabs (gsize_2)) (Z.max (1) (gcap_2)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (qv: Z) (rv: Z) (gsize: Z) (gcap: Z) (tu: Z) (tv: Z) (retval: Z) (z__mp_alloc: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign rv size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign tv_v size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (same_sign old gsize )) (PreH6 : (z__mp_alloc = (Z.max (1) (gcap)))) (PreH7 : (tu <> 0)) (PreH8 : (tv <> 0)) (PreH9 : (mpz_div_qr_math 2 tu_v tv_v qv rv )) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : (tv_v <= UINT_MAX)) (PreH14 : ((tv_v % ( 2 ) ) = 1)) (PreH15 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH16 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))) (PreH17 : (gcap >= 0)) (PreH18 : (gcap <= INT_MAX)) (PreH19 : ((Zabs (gsize)) <= gcap)) (PreH20 : (same_sign old gsize )),
  (mpd_store_Z_compact_read0 ptr_2 (Zabs (rv)) (Zabs (size_2)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tv_v)) (Zabs (size)) )
  **  (mpd_store_Z_compact UINT_MOD retval (Zabs (old)) (Zabs (gsize)) )
  **  (UIntArray.undef_seg retval (Zabs (gsize)) (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (tdata: (@list Z))  (vdata: (@list Z))  (gcap_2: Z) ,
  “ (size = 1) ”
  &&  “ (z__mp_alloc = (Z.max (1) (gcap_2))) ”
  &&  “ (z__mp_alloc = (Z.max (1) (gcap_2))) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (((@Znth Z) (0) (vdata) (0)) > 0) ”
  &&  “ (gcap_2 >= 0) ”
  &&  “ (gcap_2 <= INT_MAX) ”
  &&  “ ((Zabs (gsize)) <= gcap_2) ”
  &&  “ (same_sign old gsize ) ”
  &&  “ (0 <= ((@Znth Z) (0) ((mpd_read0_data (tdata))) (0))) ”
  &&  “ (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) <= UINT_MAX) ”
  &&  “ (0 <= ((@Znth Z) (0) (vdata) (0))) ”
  &&  “ (((@Znth Z) (0) (vdata) (0)) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (tdata)) = (Zabs (size_2))) ”
  &&  “ (((@Zlength Z) (vdata)) = 1) ”
  &&  “ ((last (tdata) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD tdata ) ”
  &&  “ (list_within_bound UINT_MOD vdata ) ”
  &&  “ ((list_to_Z (UINT_MOD) (tdata)) = ((@Znth Z) (0) ((mpd_read0_data (tdata))) (0))) ”
  &&  “ ((list_to_Z (UINT_MOD) (vdata)) = ((@Znth Z) (0) (vdata) (0))) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0))) (((@Znth Z) (0) (vdata) (0)))) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0))) (((@Znth Z) (0) (vdata) (0)))) )) ”
  &&  (UIntArray.full ptr_2 (Zmax ((Zabs (size_2))) (1)) (mpd_read0_data (tdata)) )
  **  (UIntArray.full ptr 1 vdata )
  **  (UIntArray.undef_seg ptr 1 cap )
  **  (mpd_store_Z_compact UINT_MOD retval (Zabs (old)) (Zabs (gsize)) )
  **  (UIntArray.undef_seg retval (Zabs (gsize)) (Z.max (1) (gcap_2)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_7 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gp = g__mp_d)) (PreH4 : (gz_v >= 0)) (PreH5 : (tv_val > 0)) (PreH6 : (vsize = 1)) (PreH7 : (gcap >= 0)) (PreH8 : (gcap <= INT_MAX)) (PreH9 : ((Zabs (gsize)) <= gcap)) (PreH10 : (same_sign old gsize )) (PreH11 : (0 <= rem)) (PreH12 : (rem <= UINT_MAX)) (PreH13 : (0 <= tv_val)) (PreH14 : (tv_val <= UINT_MAX)) (PreH15 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH16 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH17 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH18 : (((@Zlength Z) (vdata)) = 1)) (PreH19 : ((last (tdata) (1)) >= 1)) (PreH20 : (list_within_bound UINT_MOD tdata )) (PreH21 : (list_within_bound UINT_MOD vdata )) (PreH22 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH23 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH24 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH25 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH26 : (g__mp_alloc = (Z.max (1) (gcap)))),
  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.full tptr (Zmax ((Zabs (tsize))) (1)) (mpd_read0_data (tdata)) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.full vptr 1 vdata )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  (mpd_store_Z_compact UINT_MOD gp (Zabs (old)) (Zabs (gsize)) )
  **  (UIntArray.undef_seg gp (Zabs (gsize)) (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (rem_2: Z)  (tv_val_2: Z)  (tptr_2: Z)  (tsize_2: Z)  (tcap_2: Z)  (tdata_2: (@list Z))  (vptr_2: Z)  (vsize_2: Z)  (vcap_2: Z)  (vdata_2: (@list Z))  (gsize_2: Z)  (gcap_2: Z)  (g__mp_d_2: Z)  (g__mp_alloc_2: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gp = g__mp_d_2) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tv_val_2 > 0) ”
  &&  “ (vsize_2 = 1) ”
  &&  “ (gcap_2 >= 0) ”
  &&  “ (gcap_2 <= INT_MAX) ”
  &&  “ ((Zabs (gsize_2)) <= gcap_2) ”
  &&  “ (same_sign old gsize_2 ) ”
  &&  “ (0 <= rem_2) ”
  &&  “ (rem_2 <= UINT_MAX) ”
  &&  “ (0 <= tv_val_2) ”
  &&  “ (tv_val_2 <= UINT_MAX) ”
  &&  “ (((@Znth Z) (0) ((mpd_read0_data (tdata_2))) (0)) = rem_2) ”
  &&  “ (((@Znth Z) (0) (vdata_2) (0)) = tv_val_2) ”
  &&  “ (((@Zlength Z) (tdata_2)) = (Zabs (tsize_2))) ”
  &&  “ (((@Zlength Z) (vdata_2)) = 1) ”
  &&  “ ((last (tdata_2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD tdata_2 ) ”
  &&  “ (list_within_bound UINT_MOD vdata_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (tdata_2)) = rem_2) ”
  &&  “ ((list_to_Z (UINT_MOD) (vdata_2)) = tv_val_2) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (rem_2) (tv_val_2)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem_2) (tv_val_2)) )) ”
  &&  “ (g__mp_alloc_2 = (Z.max (1) (gcap_2))) ”
  &&  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d_2)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize_2)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap_2)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr_2)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize_2)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap_2)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr_2)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize_2)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc_2)
  **  (UIntArray.seg tptr_2 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata_2)))) )
  **  (UIntArray.seg tptr_2 1 (Zmax ((Zabs (tsize_2))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize_2))) (1))) ((mpd_read0_data (tdata_2)))) )
  **  (UIntArray.undef_seg tptr_2 (Zmax ((Zabs (tsize_2))) (1)) tcap_2 )
  **  (UIntArray.seg vptr_2 0 1 ((@sublist Z) (0) (1) (vdata_2)) )
  **  (UIntArray.undef_seg vptr_2 1 vcap_2 )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap_2)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gp = g__mp_d)) (PreH4 : (gz_v >= 0)) (PreH5 : (tv_val > 0)) (PreH6 : (vsize = 1)) (PreH7 : (gcap >= 0)) (PreH8 : (gcap <= INT_MAX)) (PreH9 : ((Zabs (gsize)) <= gcap)) (PreH10 : (same_sign old gsize )) (PreH11 : (0 <= rem)) (PreH12 : (rem <= UINT_MAX)) (PreH13 : (0 <= tv_val)) (PreH14 : (tv_val <= UINT_MAX)) (PreH15 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH16 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH17 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH18 : (((@Zlength Z) (vdata)) = 1)) (PreH19 : ((last (tdata) (1)) >= 1)) (PreH20 : (list_within_bound UINT_MOD tdata )) (PreH21 : (list_within_bound UINT_MOD vdata )) (PreH22 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH23 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH24 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH25 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH26 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.full tptr (Zmax ((Zabs (tsize))) (1)) (mpd_read0_data (tdata)) )
  **  (UIntArray.full vptr 1 vdata )
  **  (mpd_store_Z_compact UINT_MOD gp (Zabs (old)) (Zabs (gsize)) )
  **  (UIntArray.undef_seg gp (Zabs (gsize)) (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (tdata_2: (@list Z))  (vdata_2: (@list Z))  (gcap_2: Z)  (x: Z) ,
  “ (g__mp_alloc = (Z.max (1) (gcap_2))) ”
  &&  “ (vsize = 1) ”
  &&  “ (g__mp_alloc = (Z.max (1) (gcap_2))) ”
  &&  “ (vsize = 1) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gp = g__mp_d) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (((@Znth Z) (0) (vdata_2) (0)) > 0) ”
  &&  “ (gcap_2 >= 0) ”
  &&  “ (gcap_2 <= INT_MAX) ”
  &&  “ ((Zabs (gsize)) <= gcap_2) ”
  &&  “ (same_sign old gsize ) ”
  &&  “ (0 <= ((@Znth Z) (0) ((mpd_read0_data (tdata_2))) (0))) ”
  &&  “ (((@Znth Z) (0) ((mpd_read0_data (tdata_2))) (0)) <= UINT_MAX) ”
  &&  “ (0 <= ((@Znth Z) (0) (vdata_2) (0))) ”
  &&  “ (((@Znth Z) (0) (vdata_2) (0)) <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (tdata_2)) = (Zabs (tsize))) ”
  &&  “ (((@Zlength Z) (vdata_2)) = 1) ”
  &&  “ ((last (tdata_2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD tdata_2 ) ”
  &&  “ (list_within_bound UINT_MOD vdata_2 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (tdata_2)) = ((@Znth Z) (0) ((mpd_read0_data (tdata_2))) (0))) ”
  &&  “ ((list_to_Z (UINT_MOD) (vdata_2)) = ((@Znth Z) (0) (vdata_2) (0))) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (((@Znth Z) (0) ((mpd_read0_data (tdata_2))) (0))) (((@Znth Z) (0) (vdata_2) (0)))) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (((@Znth Z) (0) ((mpd_read0_data (tdata_2))) (0))) (((@Znth Z) (0) (vdata_2) (0)))) )) ”
  &&  ((gp) # UInt  |-> x)
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata_2)))) )
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata_2)))) )
  **  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata_2)) )
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap_2)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_8_1 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu (tv_v - odd ) )
  **  (store_Z tv odd )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (tu_v_2: Z)  (tv_v_2: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v_2 > 0) ”
  &&  “ (tv_v_2 > 0) ”
  &&  “ ((tv_v_2 % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v_2) (tv_v_2)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v_2) (tv_v_2)) )) ”
  &&  (store_Z tu tu_v_2 )
  **  (store_Z tv tv_v_2 )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  TT && emp 
|--
  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd ((tv_v - odd )) (odd)) )) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd ((tv_v - odd )) (odd)) gz_v ) ”
  &&  emp
).

Definition mpz_gcd_entail_wit_8_1_split_goal_1 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd ((tv_v - odd )) (odd)) ))
.

Definition mpz_gcd_entail_wit_8_1_split_goal_2 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (mpz_mul_2exp_fits (Zgcd ((tv_v - odd )) (odd)) gz_v )
.

Definition mpz_gcd_entail_wit_8_2 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu (odd - tv_v ) )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (tu_v_2: Z)  (tv_v_2: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v_2 > 0) ”
  &&  “ (tv_v_2 > 0) ”
  &&  “ ((tv_v_2 % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v_2) (tv_v_2)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v_2) (tv_v_2)) )) ”
  &&  (store_Z tu tu_v_2 )
  **  (store_Z tv tv_v_2 )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  TT && emp 
|--
  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd ((odd - tv_v )) (tv_v)) )) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd ((odd - tv_v )) (tv_v)) gz_v ) ”
  &&  emp
).

Definition mpz_gcd_entail_wit_8_2_split_goal_1 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd ((odd - tv_v )) (tv_v)) ))
.

Definition mpz_gcd_entail_wit_8_2_split_goal_2 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (mpz_mul_2exp_fits (Zgcd ((odd - tv_v )) (tv_v)) gz_v )
.

Definition mpz_gcd_entail_wit_9_1 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z g odd )
  **  (store_Z retval_2 old )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z v zv )
  **  (store_Z u zu )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd retval_3 ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (retval_3)) )) ”
  &&  (store_Z g g_odd )
  **  (store_Z retval tu_final )
  **  (store_Z retval_2 tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z g odd )
  **  (store_Z retval_2 old )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  (store_Z v zv )
  **  (store_Z u zu )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (same_sign tu_final size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd retval_3 ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (retval_3)) )) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tu_final)) (Zabs (size_3)) )
  **  (store_Z g g_odd )
  **  (store_Z retval_2 tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_9_2 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z g odd )
  **  (store_Z retval_2 old )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z v zv )
  **  (store_Z u zu )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_4 >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd retval_4 ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (retval_4)) )) ”
  &&  (store_Z g g_odd )
  **  (store_Z retval tu_final )
  **  (store_Z retval_2 tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z g odd )
  **  (store_Z retval_2 old )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  (store_Z v zv )
  **  (store_Z u zu )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (same_sign tu_final size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_4 >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd retval_4 ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (retval_4)) )) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tu_final)) (Zabs (size_3)) )
  **  (store_Z g g_odd )
  **  (store_Z retval_2 tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_9_3 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z g odd_2 )
  **  (store_Z retval_2 old )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z v zv )
  **  (store_Z u zu )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd retval_3 ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (retval_3)) )) ”
  &&  (store_Z g g_odd )
  **  (store_Z retval tu_final )
  **  (store_Z retval_2 tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z g odd_2 )
  **  (store_Z retval_2 old )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  (store_Z v zv )
  **  (store_Z u zu )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (same_sign tu_final size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd retval_3 ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (retval_3)) )) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tu_final)) (Zabs (size_3)) )
  **  (store_Z g g_odd )
  **  (store_Z retval_2 tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_9_4 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z g odd_2 )
  **  (store_Z retval_2 old )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z v zv )
  **  (store_Z u zu )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_4 >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd retval_4 ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (retval_4)) )) ”
  &&  (store_Z g g_odd )
  **  (store_Z retval tu_final )
  **  (store_Z retval_2 tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z g odd_2 )
  **  (store_Z retval_2 old )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  (store_Z v zv )
  **  (store_Z u zu )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (same_sign tu_final size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_4 >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd retval_4 ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (retval_4)) )) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size_3)) cap_3 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tu_final)) (Zabs (size_3)) )
  **  (store_Z g g_odd )
  **  (store_Z retval_2 tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_9_5 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (odd = tv_v)) (PreH3 : (retval_2 = 0)) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z g tv_v )
  **  (store_Z tu old )
  **  (store_Z tv tv_v )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  (store_Z g g_odd )
  **  (store_Z tu tu_final )
  **  (store_Z tv tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (odd = tv_v)) (PreH3 : (retval_2 = 0)) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  TT && emp 
|--
  “ ((Zgcd (zu) (zv)) = (tv_v * (Z.pow (2) (gz_v)) )) ”
  &&  “ (mpz_mul_2exp_fits tv_v gz_v ) ”
  &&  emp
).

Definition mpz_gcd_entail_wit_9_5_split_goal_1 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (odd = tv_v)) (PreH3 : (retval_2 = 0)) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((Zgcd (zu) (zv)) = (tv_v * (Z.pow (2) (gz_v)) ))
.

Definition mpz_gcd_entail_wit_9_5_split_goal_2 :=
forall (zu: Z) (zv: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (odd = tv_v)) (PreH3 : (retval_2 = 0)) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (mpz_mul_2exp_fits tv_v gz_v )
.

Definition mpz_gcd_entail_wit_9_6 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (Zgcd ((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0)) ((Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0))))) (PreH3 : (tu <> 0)) (PreH4 : (tv <> 0)) (PreH5 : (gp = g__mp_d)) (PreH6 : (gz_v >= 0)) (PreH7 : (tv_val > 0)) (PreH8 : (vsize = 1)) (PreH9 : (gcap >= 0)) (PreH10 : (gcap <= INT_MAX)) (PreH11 : ((Zabs (gsize)) <= gcap)) (PreH12 : (same_sign old gsize )) (PreH13 : (0 <= rem)) (PreH14 : (rem <= UINT_MAX)) (PreH15 : (0 <= tv_val)) (PreH16 : (tv_val <= UINT_MAX)) (PreH17 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH18 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH19 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH20 : (((@Zlength Z) (vdata)) = 1)) (PreH21 : ((last (tdata) (1)) >= 1)) (PreH22 : (list_within_bound UINT_MOD tdata )) (PreH23 : (list_within_bound UINT_MOD vdata )) (PreH24 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH25 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH26 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH27 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH28 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |-> retval)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  (store_Z g g_odd )
  **  (store_Z tu tu_final )
  **  (store_Z tv tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z) (retval: Z)  (PreH1 : (retval <= UINT_MAX)) (PreH2 : (retval >= 0)) (PreH3 : (retval = 0)) (PreH4 : (retval = (Zgcd ((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0)) ((Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0))))) (PreH5 : (tu <> 0)) (PreH6 : (tv <> 0)) (PreH7 : (gp = g__mp_d)) (PreH8 : (gz_v >= 0)) (PreH9 : (tv_val > 0)) (PreH10 : (vsize = 1)) (PreH11 : (gcap >= 0)) (PreH12 : (gcap <= INT_MAX)) (PreH13 : ((Zabs (gsize)) <= gcap)) (PreH14 : (same_sign old gsize )) (PreH15 : (0 <= rem)) (PreH16 : (rem <= UINT_MAX)) (PreH17 : (0 <= tv_val)) (PreH18 : (tv_val <= UINT_MAX)) (PreH19 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH20 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH21 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH22 : (((@Zlength Z) (vdata)) = 1)) (PreH23 : ((last (tdata) (1)) >= 1)) (PreH24 : (list_within_bound UINT_MOD tdata )) (PreH25 : (list_within_bound UINT_MOD vdata )) (PreH26 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH27 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH28 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH29 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH30 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |-> retval)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (same_sign tv_final vsize ) ”
  &&  “ ((Zabs (vsize)) <= vcap) ”
  &&  “ (same_sign tu_final tsize ) ”
  &&  “ ((Zabs (tsize)) <= tcap) ”
  &&  “ (same_sign g_odd 0 ) ”
  &&  “ ((Zabs (0)) <= g__mp_alloc) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (tv_final)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg tptr (Zabs (tsize)) tcap )
  **  (mpd_store_Z_compact UINT_MOD tptr (Zabs (tu_final)) (Zabs (tsize)) )
  **  (UIntArray.undef_seg g__mp_d (Zabs (0)) g__mp_alloc )
  **  (mpd_store_Z_compact UINT_MOD g__mp_d (Zabs (g_odd)) (Zabs (0)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_entail_wit_9_7 :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (Zgcd ((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0)) ((Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0))))) (PreH3 : (tu <> 0)) (PreH4 : (tv <> 0)) (PreH5 : (gp = g__mp_d)) (PreH6 : (gz_v >= 0)) (PreH7 : (tv_val > 0)) (PreH8 : (vsize = 1)) (PreH9 : (gcap >= 0)) (PreH10 : (gcap <= INT_MAX)) (PreH11 : ((Zabs (gsize)) <= gcap)) (PreH12 : (same_sign old gsize )) (PreH13 : (0 <= rem)) (PreH14 : (rem <= UINT_MAX)) (PreH15 : (0 <= tv_val)) (PreH16 : (tv_val <= UINT_MAX)) (PreH17 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH18 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH19 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH20 : (((@Zlength Z) (vdata)) = 1)) (PreH21 : ((last (tdata) (1)) >= 1)) (PreH22 : (list_within_bound UINT_MOD tdata )) (PreH23 : (list_within_bound UINT_MOD vdata )) (PreH24 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH25 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH26 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH27 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH28 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |-> retval)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  (store_Z g g_odd )
  **  (store_Z tu tu_final )
  **  (store_Z tv tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z) (retval: Z)  (PreH1 : (retval <= UINT_MAX)) (PreH2 : (retval >= 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval = (Zgcd ((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0)) ((Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0))))) (PreH5 : (tu <> 0)) (PreH6 : (tv <> 0)) (PreH7 : (gp = g__mp_d)) (PreH8 : (gz_v >= 0)) (PreH9 : (tv_val > 0)) (PreH10 : (vsize = 1)) (PreH11 : (gcap >= 0)) (PreH12 : (gcap <= INT_MAX)) (PreH13 : ((Zabs (gsize)) <= gcap)) (PreH14 : (same_sign old gsize )) (PreH15 : (0 <= rem)) (PreH16 : (rem <= UINT_MAX)) (PreH17 : (0 <= tv_val)) (PreH18 : (tv_val <= UINT_MAX)) (PreH19 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH20 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH21 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH22 : (((@Zlength Z) (vdata)) = 1)) (PreH23 : ((last (tdata) (1)) >= 1)) (PreH24 : (list_within_bound UINT_MOD tdata )) (PreH25 : (list_within_bound UINT_MOD vdata )) (PreH26 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH27 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH28 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH29 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH30 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |-> retval)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (g_odd: Z)  (tu_final: Z)  (tv_final: Z) ,
  “ (same_sign tv_final vsize ) ”
  &&  “ ((Zabs (vsize)) <= vcap) ”
  &&  “ (same_sign tu_final tsize ) ”
  &&  “ ((Zabs (tsize)) <= tcap) ”
  &&  “ (same_sign g_odd 1 ) ”
  &&  “ ((Zabs (1)) <= g__mp_alloc) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (tv_final)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg tptr (Zabs (tsize)) tcap )
  **  (mpd_store_Z_compact UINT_MOD tptr (Zabs (tu_final)) (Zabs (tsize)) )
  **  (UIntArray.undef_seg g__mp_d (Zabs (1)) g__mp_alloc )
  **  (mpd_store_Z_compact UINT_MOD g__mp_d (Zabs (g_odd)) (Zabs (1)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_return_wit_1 :=
(
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (size: Z) (cap: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size_2 = 0)) (PreH2 : (same_sign zv size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (size <> 0)) (PreH5 : (same_sign zu size )) (PreH6 : ((Zabs (size)) <= cap)),
  (store_Z g (Zabs (zu)) )
  **  (store_Z u zu )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zv)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
|--
  (store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (size: Z) (cap: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size_2 = 0)) (PreH2 : (same_sign zv size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (size <> 0)) (PreH5 : (same_sign zu size )) (PreH6 : ((Zabs (size)) <= cap)),
  (store_Z g (Zabs (zu)) )
  **  (store_Z u zu )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zv)) (Zabs (size_2)) )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zv)) (Zabs (size_2)) )
  **  (store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z u zu )
).

Definition mpz_gcd_return_wit_1_split_goal_spatial :=
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (size: Z) (cap: Z) (ptr: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size_2 = 0)) (PreH2 : (same_sign zv size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (size <> 0)) (PreH5 : (same_sign zu size )) (PreH6 : ((Zabs (size)) <= cap)),
  (store_Z g (Zabs (zu)) )
  **  (store_Z u zu )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zv)) (Zabs (size_2)) )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zv)) (Zabs (size_2)) )
  **  (store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z u zu )
.

Definition mpz_gcd_return_wit_2 :=
(
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 0)) (PreH2 : (same_sign zu size )) (PreH3 : ((Zabs (size)) <= cap)),
  (store_Z g (Zabs (zv)) )
  **  (store_Z v zv )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  (store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (zu: Z) (zv: Z) (g: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 0)) (PreH2 : (same_sign zu size )) (PreH3 : ((Zabs (size)) <= cap)),
  (store_Z g (Zabs (zv)) )
  **  (store_Z v zv )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  (store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z v zv )
).

Definition mpz_gcd_return_wit_2_split_goal_spatial :=
forall (zu: Z) (zv: Z) (g: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 0)) (PreH2 : (same_sign zu size )) (PreH3 : ((Zabs (size)) <= cap)),
  (store_Z g (Zabs (zv)) )
  **  (store_Z v zv )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  (store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z v zv )
.

Definition mpz_gcd_return_wit_3 :=
(
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (g_odd: Z) (gz_v: Z) (tu: Z) (tv: Z)  (PreH1 : (g = g)) (PreH2 : (tu <> 0)) (PreH3 : (tv <> 0)) (PreH4 : (gz_v >= 0)) (PreH5 : (mpz_mul_2exp_fits g_odd gz_v )) (PreH6 : ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) ))),
  (store_Z g (g_odd * (Z.pow (2) (gz_v)) ) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  (store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
) \/
(
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (g_odd: Z) (gz_v: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (mpz_mul_2exp_fits g_odd gz_v )) (PreH5 : ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) ))),
  (store_Z g (g_odd * (Z.pow (2) (gz_v)) ) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  (store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
).

Definition mpz_gcd_return_wit_3_split_goal_spatial :=
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (g_odd: Z) (gz_v: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (mpz_mul_2exp_fits g_odd gz_v )) (PreH5 : ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) ))),
  (store_Z g (g_odd * (Z.pow (2) (gz_v)) ) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  (store_Z g (Zgcd (zu) (zv)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_1 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) ,
  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign zu size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z g old )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_2 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 0)) (PreH2 : (same_sign zu size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z g old )
  **  (store_Z v zv )
|--
  “ (size = 0) ”
  &&  “ (same_sign zu size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (store_Z g old )
  **  (store_Z v zv )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_gcd_partial_solve_wit_3 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 0)) (PreH2 : (same_sign zu size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z g old )
  **  (store_Z v zv )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign zv size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (size <> 0) ”
  &&  “ (same_sign zu size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (zv)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_4 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size_2 = 0)) (PreH2 : (same_sign zv size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (size <> 0)) (PreH5 : (same_sign zu size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (zv)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (zu)) (Zabs (size)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z g old )
|--
  “ (size_2 = 0) ”
  &&  “ (same_sign zv size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (size <> 0) ”
  &&  “ (same_sign zu size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (store_Z g old )
  **  (store_Z u zu )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (zv)) (Zabs (size_2)) )
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (v) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
.

Definition mpz_gcd_partial_solve_wit_5 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z)  (PreH1 : ((Zabs (zu)) > 0)) (PreH2 : ((Zabs (zv)) > 0)) (PreH3 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_6 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((Zabs (zu)) > 0)) (PreH3 : ((Zabs (zv)) > 0)) (PreH4 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_7 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : ((Zabs (zu)) > 0)) (PreH4 : ((Zabs (zv)) > 0)) (PreH5 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_8 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : ((Zabs (zu)) > 0)) (PreH4 : ((Zabs (zv)) > 0)) (PreH5 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z retval 0 )
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_9 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : ((Zabs (zu)) > 0)) (PreH4 : ((Zabs (zv)) > 0)) (PreH5 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval 0 )
  **  (store_Z u zu )
  **  (store_Z retval_2 0 )
  **  (store_Z g old )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_10 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : ((Zabs (zu)) > 0)) (PreH4 : ((Zabs (zv)) > 0)) (PreH5 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z retval (Zabs (zu)) )
  **  (store_Z u zu )
  **  (store_Z retval_2 0 )
  **  (store_Z g old )
  **  (store_Z v zv )
|--
  “ ((Zabs (zu)) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval (Zabs (zu)) )
  **  (store_Z u zu )
  **  (store_Z retval_2 0 )
  **  (store_Z g old )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_11 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z)  (PreH1 : (0 <= retval_3)) (PreH2 : (odd > 0)) (PreH3 : ((odd % ( 2 ) ) = 1)) (PreH4 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((Zabs (zu)) > 0)) (PreH8 : ((Zabs (zv)) > 0)) (PreH9 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z retval odd )
  **  (store_Z u zu )
  **  (store_Z retval_2 0 )
  **  (store_Z g old )
  **  (store_Z v zv )
|--
  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z v zv )
  **  (store_Z retval odd )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_12 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z)  (PreH1 : (0 <= retval_3)) (PreH2 : (odd > 0)) (PreH3 : ((odd % ( 2 ) ) = 1)) (PreH4 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval <> 0)) (PreH7 : ((Zabs (zu)) > 0)) (PreH8 : ((Zabs (zv)) > 0)) (PreH9 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z retval_2 (Zabs (zv)) )
  **  (store_Z v zv )
  **  (store_Z retval odd )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ ((Zabs (zv)) > 0) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval_2 (Zabs (zv)) )
  **  (store_Z v zv )
  **  (store_Z retval odd )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_13 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z)  (PreH1 : (retval_3 < retval_4)) (PreH2 : (0 <= retval_4)) (PreH3 : (odd_2 > 0)) (PreH4 : ((odd_2 % ( 2 ) ) = 1)) (PreH5 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH6 : (0 <= retval_3)) (PreH7 : (odd > 0)) (PreH8 : ((odd % ( 2 ) ) = 1)) (PreH9 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : ((Zabs (zu)) > 0)) (PreH13 : ((Zabs (zv)) > 0)) (PreH14 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z retval odd )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 < retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_14 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z)  (PreH1 : (retval_3 >= retval_4)) (PreH2 : (0 <= retval_4)) (PreH3 : (odd_2 > 0)) (PreH4 : ((odd_2 % ( 2 ) ) = 1)) (PreH5 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH6 : (0 <= retval_3)) (PreH7 : (odd > 0)) (PreH8 : ((odd % ( 2 ) ) = 1)) (PreH9 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH10 : (retval_2 <> 0)) (PreH11 : (retval <> 0)) (PreH12 : ((Zabs (zu)) > 0)) (PreH13 : ((Zabs (zv)) > 0)) (PreH14 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z retval odd )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 >= retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_15 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign odd size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (retval_3 < retval_4)) (PreH4 : (0 <= retval_4)) (PreH5 : (odd_2 > 0)) (PreH6 : ((odd_2 % ( 2 ) ) = 1)) (PreH7 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH8 : (0 <= retval_3)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : ((Zabs (zu)) > 0)) (PreH15 : ((Zabs (zv)) > 0)) (PreH16 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 < retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (odd_2)) (Zabs (size_2)) )
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_16 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign odd size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (retval_3 >= retval_4)) (PreH4 : (0 <= retval_4)) (PreH5 : (odd_2 > 0)) (PreH6 : ((odd_2 % ( 2 ) ) = 1)) (PreH7 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH8 : (0 <= retval_3)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH12 : (retval_2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : ((Zabs (zu)) > 0)) (PreH15 : ((Zabs (zv)) > 0)) (PreH16 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 >= retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (odd_2)) (Zabs (size_2)) )
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_17 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size < size_2)) (PreH2 : (same_sign odd_2 size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign odd size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval_3 < retval_4)) (PreH7 : (0 <= retval_4)) (PreH8 : (odd_2 > 0)) (PreH9 : ((odd_2 % ( 2 ) ) = 1)) (PreH10 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (odd > 0)) (PreH13 : ((odd % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH15 : (retval_2 <> 0)) (PreH16 : (retval <> 0)) (PreH17 : ((Zabs (zu)) > 0)) (PreH18 : ((Zabs (zv)) > 0)) (PreH19 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (odd_2)) (Zabs (size_2)) )
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (size < size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 < retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval odd )
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_18 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size < size_2)) (PreH2 : (same_sign odd_2 size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign odd size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval_3 >= retval_4)) (PreH7 : (0 <= retval_4)) (PreH8 : (odd_2 > 0)) (PreH9 : ((odd_2 % ( 2 ) ) = 1)) (PreH10 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (odd > 0)) (PreH13 : ((odd % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH15 : (retval_2 <> 0)) (PreH16 : (retval <> 0)) (PreH17 : ((Zabs (zu)) > 0)) (PreH18 : ((Zabs (zv)) > 0)) (PreH19 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (odd_2)) (Zabs (size_2)) )
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (size < size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 >= retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval odd )
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_19 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size < size_2)) (PreH2 : (same_sign odd_2 size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign odd size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval_3 < retval_4)) (PreH7 : (0 <= retval_4)) (PreH8 : (odd_2 > 0)) (PreH9 : ((odd_2 % ( 2 ) ) = 1)) (PreH10 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (odd > 0)) (PreH13 : ((odd % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH15 : (retval_2 <> 0)) (PreH16 : (retval <> 0)) (PreH17 : ((Zabs (zu)) > 0)) (PreH18 : ((Zabs (zv)) > 0)) (PreH19 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z retval odd_2 )
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (retval = retval) ”
  &&  “ (retval <> 0) ”
  &&  “ (odd_2 <> 0) ”
  &&  “ (odd <> 0) ”
  &&  “ (size < size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 < retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval odd_2 )
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_20 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size < size_2)) (PreH2 : (same_sign odd_2 size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign odd size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval_3 >= retval_4)) (PreH7 : (0 <= retval_4)) (PreH8 : (odd_2 > 0)) (PreH9 : ((odd_2 % ( 2 ) ) = 1)) (PreH10 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (odd > 0)) (PreH13 : ((odd % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH15 : (retval_2 <> 0)) (PreH16 : (retval <> 0)) (PreH17 : ((Zabs (zu)) > 0)) (PreH18 : ((Zabs (zv)) > 0)) (PreH19 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z retval odd_2 )
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (retval = retval) ”
  &&  “ (retval <> 0) ”
  &&  “ (odd_2 <> 0) ”
  &&  “ (odd <> 0) ”
  &&  “ (size < size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 >= retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval odd_2 )
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_21 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size >= size_2)) (PreH2 : (same_sign odd_2 size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign odd size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval_3 < retval_4)) (PreH7 : (0 <= retval_4)) (PreH8 : (odd_2 > 0)) (PreH9 : ((odd_2 % ( 2 ) ) = 1)) (PreH10 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (odd > 0)) (PreH13 : ((odd % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH15 : (retval_2 <> 0)) (PreH16 : (retval <> 0)) (PreH17 : ((Zabs (zu)) > 0)) (PreH18 : ((Zabs (zv)) > 0)) (PreH19 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (odd_2)) (Zabs (size_2)) )
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (retval = retval) ”
  &&  “ (retval <> 0) ”
  &&  “ (odd <> 0) ”
  &&  “ (odd_2 <> 0) ”
  &&  “ (size >= size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 < retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval odd )
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_22 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (size >= size_2)) (PreH2 : (same_sign odd_2 size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (same_sign odd size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (retval_3 >= retval_4)) (PreH7 : (0 <= retval_4)) (PreH8 : (odd_2 > 0)) (PreH9 : ((odd_2 % ( 2 ) ) = 1)) (PreH10 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH11 : (0 <= retval_3)) (PreH12 : (odd > 0)) (PreH13 : ((odd % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH15 : (retval_2 <> 0)) (PreH16 : (retval <> 0)) (PreH17 : ((Zabs (zu)) > 0)) (PreH18 : ((Zabs (zv)) > 0)) (PreH19 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (odd_2)) (Zabs (size_2)) )
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (retval_2) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (retval = retval) ”
  &&  “ (retval <> 0) ”
  &&  “ (odd <> 0) ”
  &&  “ (odd_2 <> 0) ”
  &&  “ (size >= size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 >= retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z retval odd )
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_23 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z)  (PreH1 : (retval = retval)) (PreH2 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH3 : (size < size_2)) (PreH4 : (same_sign odd_2 size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign odd size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 < retval_4)) (PreH9 : (0 <= retval_4)) (PreH10 : (odd_2 > 0)) (PreH11 : ((odd_2 % ( 2 ) ) = 1)) (PreH12 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH13 : (0 <= retval_3)) (PreH14 : (odd > 0)) (PreH15 : ((odd % ( 2 ) ) = 1)) (PreH16 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)) (PreH19 : ((Zabs (zu)) > 0)) (PreH20 : ((Zabs (zv)) > 0)) (PreH21 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z_read0 retval rv )
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign rv size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (mpz_div_qr_math 2 odd_2 odd qv rv ) ”
  &&  “ (size < size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 < retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_24 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z)  (PreH1 : (retval = retval)) (PreH2 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH3 : (size < size_2)) (PreH4 : (same_sign odd_2 size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign odd size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 >= retval_4)) (PreH9 : (0 <= retval_4)) (PreH10 : (odd_2 > 0)) (PreH11 : ((odd_2 % ( 2 ) ) = 1)) (PreH12 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH13 : (0 <= retval_3)) (PreH14 : (odd > 0)) (PreH15 : ((odd % ( 2 ) ) = 1)) (PreH16 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)) (PreH19 : ((Zabs (zu)) > 0)) (PreH20 : ((Zabs (zv)) > 0)) (PreH21 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z_read0 retval rv )
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign rv size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (mpz_div_qr_math 2 odd_2 odd qv rv ) ”
  &&  “ (size < size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 >= retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_25 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z)  (PreH1 : (retval = retval)) (PreH2 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH3 : (size >= size_2)) (PreH4 : (same_sign odd_2 size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign odd size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 < retval_4)) (PreH9 : (0 <= retval_4)) (PreH10 : (odd_2 > 0)) (PreH11 : ((odd_2 % ( 2 ) ) = 1)) (PreH12 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH13 : (0 <= retval_3)) (PreH14 : (odd > 0)) (PreH15 : ((odd % ( 2 ) ) = 1)) (PreH16 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)) (PreH19 : ((Zabs (zu)) > 0)) (PreH20 : ((Zabs (zv)) > 0)) (PreH21 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z_read0 retval rv )
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign rv size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (mpz_div_qr_math 2 odd odd_2 qv rv ) ”
  &&  “ (size >= size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 < retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_26 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z)  (PreH1 : (retval = retval)) (PreH2 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH3 : (size >= size_2)) (PreH4 : (same_sign odd_2 size_2 )) (PreH5 : ((Zabs (size_2)) <= cap_2)) (PreH6 : (same_sign odd size )) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (retval_3 >= retval_4)) (PreH9 : (0 <= retval_4)) (PreH10 : (odd_2 > 0)) (PreH11 : ((odd_2 % ( 2 ) ) = 1)) (PreH12 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH13 : (0 <= retval_3)) (PreH14 : (odd > 0)) (PreH15 : ((odd % ( 2 ) ) = 1)) (PreH16 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH17 : (retval_2 <> 0)) (PreH18 : (retval <> 0)) (PreH19 : ((Zabs (zu)) > 0)) (PreH20 : ((Zabs (zv)) > 0)) (PreH21 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  (store_Z_read0 retval rv )
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  EX (ptr: Z)  (size_3: Z)  (cap_3: Z) ,
  “ (same_sign rv size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (mpz_div_qr_math 2 odd odd_2 qv rv ) ”
  &&  “ (size >= size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 >= retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
.

Definition mpz_gcd_partial_solve_wit_27 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (size_3 = 0) ”
  &&  “ (same_sign rv size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (mpz_div_qr_math 2 odd_2 odd qv rv ) ”
  &&  “ (size < size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 < retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z g old )
  **  (store_Z retval_2 odd )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z v zv )
  **  (store_Z u zu )
.

Definition mpz_gcd_partial_solve_wit_28 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd_2 odd qv rv )) (PreH5 : (size < size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (size_3 = 0) ”
  &&  “ (same_sign rv size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (mpz_div_qr_math 2 odd_2 odd qv rv ) ”
  &&  “ (size < size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 >= retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z g old )
  **  (store_Z retval_2 odd )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z v zv )
  **  (store_Z u zu )
.

Definition mpz_gcd_partial_solve_wit_29 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 < retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (size_3 = 0) ”
  &&  “ (same_sign rv size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (mpz_div_qr_math 2 odd odd_2 qv rv ) ”
  &&  “ (size >= size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 < retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z g old )
  **  (store_Z retval_2 odd_2 )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z v zv )
  **  (store_Z u zu )
.

Definition mpz_gcd_partial_solve_wit_30 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (odd: Z) (retval_4: Z) (odd_2: Z) (size: Z) (cap: Z) (size_2: Z) (cap_2: Z) (qv: Z) (rv: Z) (ptr: Z) (size_3: Z) (cap_3: Z)  (PreH1 : (size_3 = 0)) (PreH2 : (same_sign rv size_3 )) (PreH3 : ((Zabs (size_3)) <= cap_3)) (PreH4 : (mpz_div_qr_math 2 odd odd_2 qv rv )) (PreH5 : (size >= size_2)) (PreH6 : (same_sign odd_2 size_2 )) (PreH7 : ((Zabs (size_2)) <= cap_2)) (PreH8 : (same_sign odd size )) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (retval_3 >= retval_4)) (PreH11 : (0 <= retval_4)) (PreH12 : (odd_2 > 0)) (PreH13 : ((odd_2 % ( 2 ) ) = 1)) (PreH14 : ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) ))) (PreH15 : (0 <= retval_3)) (PreH16 : (odd > 0)) (PreH17 : ((odd % ( 2 ) ) = 1)) (PreH18 : ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) ))) (PreH19 : (retval_2 <> 0)) (PreH20 : (retval <> 0)) (PreH21 : ((Zabs (zu)) > 0)) (PreH22 : ((Zabs (zv)) > 0)) (PreH23 : (mpz_one_limb_headroom (Zgcd (zu) (zv)) )),
  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z retval_2 odd_2 )
  **  (store_Z v zv )
  **  (store_Z u zu )
  **  (store_Z g old )
|--
  “ (size_3 = 0) ”
  &&  “ (same_sign rv size_3 ) ”
  &&  “ ((Zabs (size_3)) <= cap_3) ”
  &&  “ (mpz_div_qr_math 2 odd odd_2 qv rv ) ”
  &&  “ (size >= size_2) ”
  &&  “ (same_sign odd_2 size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_3 >= retval_4) ”
  &&  “ (0 <= retval_4) ”
  &&  “ (odd_2 > 0) ”
  &&  “ ((odd_2 % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zv)) = (odd_2 * (Z.pow (2) (retval_4)) )) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ ((Zabs (zu)) = (odd * (Z.pow (2) (retval_3)) )) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((Zabs (zu)) > 0) ”
  &&  “ ((Zabs (zv)) > 0) ”
  &&  “ (mpz_one_limb_headroom (Zgcd (zu) (zv)) ) ”
  &&  (store_Z g old )
  **  (store_Z retval_2 odd_2 )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_3)
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size_3))) (1)) cap_3 )
  **  (mpd_store_Z_compact_read0 ptr (Zabs (rv)) (Zabs (size_3)) )
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_3)
  **  (store_Z v zv )
  **  (store_Z u zu )
.

Definition mpz_gcd_partial_solve_wit_31 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (tu_v > 0)) (PreH5 : (tv_v > 0)) (PreH6 : ((tv_v % ( 2 ) ) = 1)) (PreH7 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH8 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu tu_v )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu_v > 0) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z tu tu_v )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_32 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z)  (PreH1 : (0 <= retval)) (PreH2 : (odd > 0)) (PreH3 : ((odd % ( 2 ) ) = 1)) (PreH4 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH5 : (tu <> 0)) (PreH6 : (tv <> 0)) (PreH7 : (gz_v >= 0)) (PreH8 : (tu_v > 0)) (PreH9 : (tv_v > 0)) (PreH10 : ((tv_v % ( 2 ) ) = 1)) (PreH11 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH12 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= retval) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (tu_v = (odd * (Z.pow (2) (retval)) )) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_33 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (odd = tv_v)) (PreH3 : (retval_2 = 0)) (PreH4 : (0 <= retval)) (PreH5 : (odd > 0)) (PreH6 : ((odd % ( 2 ) ) = 1)) (PreH7 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH8 : (tu <> 0)) (PreH9 : (tv <> 0)) (PreH10 : (gz_v >= 0)) (PreH11 : (tu_v > 0)) (PreH12 : (tv_v > 0)) (PreH13 : ((tv_v % ( 2 ) ) = 1)) (PreH14 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH15 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (retval_2 = 0) ”
  &&  “ (odd = tv_v) ”
  &&  “ (retval_2 = 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (tu_v = (odd * (Z.pow (2) (retval)) )) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z g old )
  **  (store_Z tu tv_v )
  **  (store_Z tv tv_v )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_34 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 < 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (odd < tv_v)) (PreH4 : (retval_2 = (-1))) (PreH5 : (0 <= retval)) (PreH6 : (odd > 0)) (PreH7 : ((odd % ( 2 ) ) = 1)) (PreH8 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH9 : (tu <> 0)) (PreH10 : (tv <> 0)) (PreH11 : (gz_v >= 0)) (PreH12 : (tu_v > 0)) (PreH13 : (tv_v > 0)) (PreH14 : ((tv_v % ( 2 ) ) = 1)) (PreH15 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH16 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (retval_2 < 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (odd < tv_v) ”
  &&  “ (retval_2 = (-1)) ”
  &&  “ (0 <= retval) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (tu_v = (odd * (Z.pow (2) (retval)) )) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_35 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 < 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (odd < tv_v)) (PreH4 : (retval_2 = (-1))) (PreH5 : (0 <= retval)) (PreH6 : (odd > 0)) (PreH7 : ((odd % ( 2 ) ) = 1)) (PreH8 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH9 : (tu <> 0)) (PreH10 : (tv <> 0)) (PreH11 : (gz_v >= 0)) (PreH12 : (tu_v > 0)) (PreH13 : (tv_v > 0)) (PreH14 : ((tv_v % ( 2 ) ) = 1)) (PreH15 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH16 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu tv_v )
  **  (store_Z tv odd )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_2 < 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (odd < tv_v) ”
  &&  “ (retval_2 = (-1)) ”
  &&  “ (0 <= retval) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (tu_v = (odd * (Z.pow (2) (retval)) )) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z tu tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_36 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z)  (PreH1 : (retval_2 >= 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (odd > tv_v)) (PreH4 : (retval_2 = 1)) (PreH5 : (0 <= retval)) (PreH6 : (odd > 0)) (PreH7 : ((odd % ( 2 ) ) = 1)) (PreH8 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH9 : (tu <> 0)) (PreH10 : (tv <> 0)) (PreH11 : (gz_v >= 0)) (PreH12 : (tu_v > 0)) (PreH13 : (tv_v > 0)) (PreH14 : ((tv_v % ( 2 ) ) = 1)) (PreH15 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH16 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign tv_v size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_2 >= 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (odd > tv_v) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (0 <= retval) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (tu_v = (odd * (Z.pow (2) (retval)) )) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tv_v)) (Zabs (size)) )
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z tu odd )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_37 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (tu_v > 0)) (PreH5 : (tv_v > 0)) (PreH6 : (tv_v <= UINT_MAX)) (PreH7 : ((tv_v % ( 2 ) ) = 1)) (PreH8 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH9 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  (store_Z tu tu_v )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu = tu) ”
  &&  “ (tu <> 0) ”
  &&  “ (tu_v <> 0) ”
  &&  “ (tv_v <> 0) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ (tv_v <= UINT_MAX) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z tu tu_v )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_38 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (qv: Z) (rv: Z) (gptr: Z) (gsize: Z) (gcap: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (mpz_div_qr_math 2 tu_v tv_v qv rv )) (PreH4 : (gz_v >= 0)) (PreH5 : (tu_v > 0)) (PreH6 : (tv_v > 0)) (PreH7 : (tv_v <= UINT_MAX)) (PreH8 : ((tv_v % ( 2 ) ) = 1)) (PreH9 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH10 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))) (PreH11 : (gcap >= 0)) (PreH12 : (gcap <= INT_MAX)) (PreH13 : ((Zabs (gsize)) <= gcap)) (PreH14 : (same_sign old gsize )),
  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> gcap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> gptr)
  **  (store_Z_read0 tu rv )
  **  (store_Z tv tv_v )
  **  (mpd_store_Z_compact UINT_MOD gptr (Zabs (old)) (Zabs (gsize)) )
  **  (UIntArray.undef_seg gptr (Zabs (gsize)) gcap )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (gcap >= 0) ”
  &&  “ (gcap <= INT_MAX) ”
  &&  “ (1 >= 0) ”
  &&  “ (1 <= INT_MAX) ”
  &&  “ ((Zabs (gsize)) <= gcap) ”
  &&  “ (same_sign old gsize ) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (mpz_div_qr_math 2 tu_v tv_v qv rv ) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ (tv_v <= UINT_MAX) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  “ (gcap >= 0) ”
  &&  “ (gcap <= INT_MAX) ”
  &&  “ ((Zabs (gsize)) <= gcap) ”
  &&  “ (same_sign old gsize ) ”
  &&  (mpd_store_Z_compact UINT_MOD gptr (Zabs (old)) (Zabs (gsize)) )
  **  (UIntArray.undef_seg gptr (Zabs (gsize)) gcap )
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> gcap)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> gptr)
  **  (store_Z_read0 tu rv )
  **  (store_Z tv tv_v )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_39 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gp = g__mp_d)) (PreH4 : (gz_v >= 0)) (PreH5 : (tv_val > 0)) (PreH6 : (vsize = 1)) (PreH7 : (gcap >= 0)) (PreH8 : (gcap <= INT_MAX)) (PreH9 : ((Zabs (gsize)) <= gcap)) (PreH10 : (same_sign old gsize )) (PreH11 : (0 <= rem)) (PreH12 : (rem <= UINT_MAX)) (PreH13 : (0 <= tv_val)) (PreH14 : (tv_val <= UINT_MAX)) (PreH15 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH16 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH17 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH18 : (((@Zlength Z) (vdata)) = 1)) (PreH19 : ((last (tdata) (1)) >= 1)) (PreH20 : (list_within_bound UINT_MOD tdata )) (PreH21 : (list_within_bound UINT_MOD vdata )) (PreH22 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH23 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH24 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH25 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH26 : (g__mp_alloc = (Z.max (1) (gcap)))),
  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gp = g__mp_d) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tv_val > 0) ”
  &&  “ (vsize = 1) ”
  &&  “ (gcap >= 0) ”
  &&  “ (gcap <= INT_MAX) ”
  &&  “ ((Zabs (gsize)) <= gcap) ”
  &&  “ (same_sign old gsize ) ”
  &&  “ (0 <= rem) ”
  &&  “ (rem <= UINT_MAX) ”
  &&  “ (0 <= tv_val) ”
  &&  “ (tv_val <= UINT_MAX) ”
  &&  “ (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem) ”
  &&  “ (((@Znth Z) (0) (vdata) (0)) = tv_val) ”
  &&  “ (((@Zlength Z) (tdata)) = (Zabs (tsize))) ”
  &&  “ (((@Zlength Z) (vdata)) = 1) ”
  &&  “ ((last (tdata) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD tdata ) ”
  &&  “ (list_within_bound UINT_MOD vdata ) ”
  &&  “ ((list_to_Z (UINT_MOD) (tdata)) = rem) ”
  &&  “ ((list_to_Z (UINT_MOD) (vdata)) = tv_val) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) )) ”
  &&  “ (g__mp_alloc = (Z.max (1) (gcap))) ”
  &&  (((tptr + (0 * sizeof(UINT)))) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0))
  **  (UIntArray.missing_i tptr 0 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_40 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gp = g__mp_d)) (PreH4 : (gz_v >= 0)) (PreH5 : (tv_val > 0)) (PreH6 : (vsize = 1)) (PreH7 : (gcap >= 0)) (PreH8 : (gcap <= INT_MAX)) (PreH9 : ((Zabs (gsize)) <= gcap)) (PreH10 : (same_sign old gsize )) (PreH11 : (0 <= rem)) (PreH12 : (rem <= UINT_MAX)) (PreH13 : (0 <= tv_val)) (PreH14 : (tv_val <= UINT_MAX)) (PreH15 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH16 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH17 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH18 : (((@Zlength Z) (vdata)) = 1)) (PreH19 : ((last (tdata) (1)) >= 1)) (PreH20 : (list_within_bound UINT_MOD tdata )) (PreH21 : (list_within_bound UINT_MOD vdata )) (PreH22 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH23 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH24 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH25 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH26 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gp = g__mp_d) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tv_val > 0) ”
  &&  “ (vsize = 1) ”
  &&  “ (gcap >= 0) ”
  &&  “ (gcap <= INT_MAX) ”
  &&  “ ((Zabs (gsize)) <= gcap) ”
  &&  “ (same_sign old gsize ) ”
  &&  “ (0 <= rem) ”
  &&  “ (rem <= UINT_MAX) ”
  &&  “ (0 <= tv_val) ”
  &&  “ (tv_val <= UINT_MAX) ”
  &&  “ (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem) ”
  &&  “ (((@Znth Z) (0) (vdata) (0)) = tv_val) ”
  &&  “ (((@Zlength Z) (tdata)) = (Zabs (tsize))) ”
  &&  “ (((@Zlength Z) (vdata)) = 1) ”
  &&  “ ((last (tdata) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD tdata ) ”
  &&  “ (list_within_bound UINT_MOD vdata ) ”
  &&  “ ((list_to_Z (UINT_MOD) (tdata)) = rem) ”
  &&  “ ((list_to_Z (UINT_MOD) (vdata)) = tv_val) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) )) ”
  &&  “ (g__mp_alloc = (Z.max (1) (gcap))) ”
  &&  (((vptr + (0 * sizeof(UINT)))) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0))
  **  (UIntArray.missing_i vptr 0 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_41_pure :=
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gp = g__mp_d)) (PreH4 : (gz_v >= 0)) (PreH5 : (tv_val > 0)) (PreH6 : (vsize = 1)) (PreH7 : (gcap >= 0)) (PreH8 : (gcap <= INT_MAX)) (PreH9 : ((Zabs (gsize)) <= gcap)) (PreH10 : (same_sign old gsize )) (PreH11 : (0 <= rem)) (PreH12 : (rem <= UINT_MAX)) (PreH13 : (0 <= tv_val)) (PreH14 : (tv_val <= UINT_MAX)) (PreH15 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH16 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH17 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH18 : (((@Zlength Z) (vdata)) = 1)) (PreH19 : ((last (tdata) (1)) >= 1)) (PreH20 : (list_within_bound UINT_MOD tdata )) (PreH21 : (list_within_bound UINT_MOD vdata )) (PreH22 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH23 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH24 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH25 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH26 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0) + (Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0) ) > 0) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0)) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0)) ”
) \/
(
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (gz_v <= UINT64_MAX)) (PreH2 : (vz_v <= UINT64_MAX)) (PreH3 : (uz_v <= UINT64_MAX)) (PreH4 : (vz_v >= 0)) (PreH5 : (uz_v >= 0)) (PreH6 : (g__mp_alloc <= INT_MAX)) (PreH7 : (gsize <= INT_MAX)) (PreH8 : (vcap <= INT_MAX)) (PreH9 : (vsize <= INT_MAX)) (PreH10 : (tcap <= INT_MAX)) (PreH11 : (tsize <= INT_MAX)) (PreH12 : (cval <= INT_MAX)) (PreH13 : (g__mp_alloc >= INT_MIN)) (PreH14 : (gsize >= INT_MIN)) (PreH15 : (vcap >= INT_MIN)) (PreH16 : (vsize >= INT_MIN)) (PreH17 : (tcap >= INT_MIN)) (PreH18 : (tsize >= INT_MIN)) (PreH19 : (cval >= INT_MIN)) (PreH20 : (tu <> 0)) (PreH21 : (tv <> 0)) (PreH22 : (gp = g__mp_d)) (PreH23 : (gz_v >= 0)) (PreH24 : (tv_val > 0)) (PreH25 : (vsize = 1)) (PreH26 : (gcap >= 0)) (PreH27 : (gcap <= INT_MAX)) (PreH28 : ((Zabs (gsize)) <= gcap)) (PreH29 : (same_sign old gsize )) (PreH30 : (0 <= rem)) (PreH31 : (rem <= UINT_MAX)) (PreH32 : (0 <= tv_val)) (PreH33 : (tv_val <= UINT_MAX)) (PreH34 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH35 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH36 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH37 : (((@Zlength Z) (vdata)) = 1)) (PreH38 : ((last (tdata) (1)) >= 1)) (PreH39 : (list_within_bound UINT_MOD tdata )) (PreH40 : (list_within_bound UINT_MOD vdata )) (PreH41 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH42 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH43 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH44 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH45 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0)) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0)) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0) <= UINT_MAX) ”
  &&  “ (((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0) + (Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0) ) > 0) ”
).

Definition mpz_gcd_partial_solve_wit_41_pure_split_goal_1 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (gz_v <= UINT64_MAX)) (PreH2 : (vz_v <= UINT64_MAX)) (PreH3 : (uz_v <= UINT64_MAX)) (PreH4 : (vz_v >= 0)) (PreH5 : (uz_v >= 0)) (PreH6 : (g__mp_alloc <= INT_MAX)) (PreH7 : (gsize <= INT_MAX)) (PreH8 : (vcap <= INT_MAX)) (PreH9 : (vsize <= INT_MAX)) (PreH10 : (tcap <= INT_MAX)) (PreH11 : (tsize <= INT_MAX)) (PreH12 : (cval <= INT_MAX)) (PreH13 : (g__mp_alloc >= INT_MIN)) (PreH14 : (gsize >= INT_MIN)) (PreH15 : (vcap >= INT_MIN)) (PreH16 : (vsize >= INT_MIN)) (PreH17 : (tcap >= INT_MIN)) (PreH18 : (tsize >= INT_MIN)) (PreH19 : (cval >= INT_MIN)) (PreH20 : (tu <> 0)) (PreH21 : (tv <> 0)) (PreH22 : (gp = g__mp_d)) (PreH23 : (gz_v >= 0)) (PreH24 : (tv_val > 0)) (PreH25 : (vsize = 1)) (PreH26 : (gcap >= 0)) (PreH27 : (gcap <= INT_MAX)) (PreH28 : ((Zabs (gsize)) <= gcap)) (PreH29 : (same_sign old gsize )) (PreH30 : (0 <= rem)) (PreH31 : (rem <= UINT_MAX)) (PreH32 : (0 <= tv_val)) (PreH33 : (tv_val <= UINT_MAX)) (PreH34 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH35 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH36 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH37 : (((@Zlength Z) (vdata)) = 1)) (PreH38 : ((last (tdata) (1)) >= 1)) (PreH39 : (list_within_bound UINT_MOD tdata )) (PreH40 : (list_within_bound UINT_MOD vdata )) (PreH41 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH42 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH43 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH44 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH45 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0)) ”
.

Definition mpz_gcd_partial_solve_wit_41_pure_split_goal_2 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (gz_v <= UINT64_MAX)) (PreH2 : (vz_v <= UINT64_MAX)) (PreH3 : (uz_v <= UINT64_MAX)) (PreH4 : (vz_v >= 0)) (PreH5 : (uz_v >= 0)) (PreH6 : (g__mp_alloc <= INT_MAX)) (PreH7 : (gsize <= INT_MAX)) (PreH8 : (vcap <= INT_MAX)) (PreH9 : (vsize <= INT_MAX)) (PreH10 : (tcap <= INT_MAX)) (PreH11 : (tsize <= INT_MAX)) (PreH12 : (cval <= INT_MAX)) (PreH13 : (g__mp_alloc >= INT_MIN)) (PreH14 : (gsize >= INT_MIN)) (PreH15 : (vcap >= INT_MIN)) (PreH16 : (vsize >= INT_MIN)) (PreH17 : (tcap >= INT_MIN)) (PreH18 : (tsize >= INT_MIN)) (PreH19 : (cval >= INT_MIN)) (PreH20 : (tu <> 0)) (PreH21 : (tv <> 0)) (PreH22 : (gp = g__mp_d)) (PreH23 : (gz_v >= 0)) (PreH24 : (tv_val > 0)) (PreH25 : (vsize = 1)) (PreH26 : (gcap >= 0)) (PreH27 : (gcap <= INT_MAX)) (PreH28 : ((Zabs (gsize)) <= gcap)) (PreH29 : (same_sign old gsize )) (PreH30 : (0 <= rem)) (PreH31 : (rem <= UINT_MAX)) (PreH32 : (0 <= tv_val)) (PreH33 : (tv_val <= UINT_MAX)) (PreH34 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH35 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH36 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH37 : (((@Zlength Z) (vdata)) = 1)) (PreH38 : ((last (tdata) (1)) >= 1)) (PreH39 : (list_within_bound UINT_MOD tdata )) (PreH40 : (list_within_bound UINT_MOD vdata )) (PreH41 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH42 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH43 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH44 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH45 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ ((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0) <= UINT_MAX) ”
.

Definition mpz_gcd_partial_solve_wit_41_pure_split_goal_3 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (gz_v <= UINT64_MAX)) (PreH2 : (vz_v <= UINT64_MAX)) (PreH3 : (uz_v <= UINT64_MAX)) (PreH4 : (vz_v >= 0)) (PreH5 : (uz_v >= 0)) (PreH6 : (g__mp_alloc <= INT_MAX)) (PreH7 : (gsize <= INT_MAX)) (PreH8 : (vcap <= INT_MAX)) (PreH9 : (vsize <= INT_MAX)) (PreH10 : (tcap <= INT_MAX)) (PreH11 : (tsize <= INT_MAX)) (PreH12 : (cval <= INT_MAX)) (PreH13 : (g__mp_alloc >= INT_MIN)) (PreH14 : (gsize >= INT_MIN)) (PreH15 : (vcap >= INT_MIN)) (PreH16 : (vsize >= INT_MIN)) (PreH17 : (tcap >= INT_MIN)) (PreH18 : (tsize >= INT_MIN)) (PreH19 : (cval >= INT_MIN)) (PreH20 : (tu <> 0)) (PreH21 : (tv <> 0)) (PreH22 : (gp = g__mp_d)) (PreH23 : (gz_v >= 0)) (PreH24 : (tv_val > 0)) (PreH25 : (vsize = 1)) (PreH26 : (gcap >= 0)) (PreH27 : (gcap <= INT_MAX)) (PreH28 : ((Zabs (gsize)) <= gcap)) (PreH29 : (same_sign old gsize )) (PreH30 : (0 <= rem)) (PreH31 : (rem <= UINT_MAX)) (PreH32 : (0 <= tv_val)) (PreH33 : (tv_val <= UINT_MAX)) (PreH34 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH35 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH36 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH37 : (((@Zlength Z) (vdata)) = 1)) (PreH38 : ((last (tdata) (1)) >= 1)) (PreH39 : (list_within_bound UINT_MOD tdata )) (PreH40 : (list_within_bound UINT_MOD vdata )) (PreH41 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH42 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH43 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH44 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH45 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= (Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0)) ”
.

Definition mpz_gcd_partial_solve_wit_41_pure_split_goal_4 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (gz_v <= UINT64_MAX)) (PreH2 : (vz_v <= UINT64_MAX)) (PreH3 : (uz_v <= UINT64_MAX)) (PreH4 : (vz_v >= 0)) (PreH5 : (uz_v >= 0)) (PreH6 : (g__mp_alloc <= INT_MAX)) (PreH7 : (gsize <= INT_MAX)) (PreH8 : (vcap <= INT_MAX)) (PreH9 : (vsize <= INT_MAX)) (PreH10 : (tcap <= INT_MAX)) (PreH11 : (tsize <= INT_MAX)) (PreH12 : (cval <= INT_MAX)) (PreH13 : (g__mp_alloc >= INT_MIN)) (PreH14 : (gsize >= INT_MIN)) (PreH15 : (vcap >= INT_MIN)) (PreH16 : (vsize >= INT_MIN)) (PreH17 : (tcap >= INT_MIN)) (PreH18 : (tsize >= INT_MIN)) (PreH19 : (cval >= INT_MIN)) (PreH20 : (tu <> 0)) (PreH21 : (tv <> 0)) (PreH22 : (gp = g__mp_d)) (PreH23 : (gz_v >= 0)) (PreH24 : (tv_val > 0)) (PreH25 : (vsize = 1)) (PreH26 : (gcap >= 0)) (PreH27 : (gcap <= INT_MAX)) (PreH28 : ((Zabs (gsize)) <= gcap)) (PreH29 : (same_sign old gsize )) (PreH30 : (0 <= rem)) (PreH31 : (rem <= UINT_MAX)) (PreH32 : (0 <= tv_val)) (PreH33 : (tv_val <= UINT_MAX)) (PreH34 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH35 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH36 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH37 : (((@Zlength Z) (vdata)) = 1)) (PreH38 : ((last (tdata) (1)) >= 1)) (PreH39 : (list_within_bound UINT_MOD tdata )) (PreH40 : (list_within_bound UINT_MOD vdata )) (PreH41 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH42 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH43 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH44 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH45 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ ((Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0) <= UINT_MAX) ”
.

Definition mpz_gcd_partial_solve_wit_41_pure_split_goal_5 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (cval: Z) (uz_v: Z) (vz_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (gz_v <= UINT64_MAX)) (PreH2 : (vz_v <= UINT64_MAX)) (PreH3 : (uz_v <= UINT64_MAX)) (PreH4 : (vz_v >= 0)) (PreH5 : (uz_v >= 0)) (PreH6 : (g__mp_alloc <= INT_MAX)) (PreH7 : (gsize <= INT_MAX)) (PreH8 : (vcap <= INT_MAX)) (PreH9 : (vsize <= INT_MAX)) (PreH10 : (tcap <= INT_MAX)) (PreH11 : (tsize <= INT_MAX)) (PreH12 : (cval <= INT_MAX)) (PreH13 : (g__mp_alloc >= INT_MIN)) (PreH14 : (gsize >= INT_MIN)) (PreH15 : (vcap >= INT_MIN)) (PreH16 : (vsize >= INT_MIN)) (PreH17 : (tcap >= INT_MIN)) (PreH18 : (tsize >= INT_MIN)) (PreH19 : (cval >= INT_MIN)) (PreH20 : (tu <> 0)) (PreH21 : (tv <> 0)) (PreH22 : (gp = g__mp_d)) (PreH23 : (gz_v >= 0)) (PreH24 : (tv_val > 0)) (PreH25 : (vsize = 1)) (PreH26 : (gcap >= 0)) (PreH27 : (gcap <= INT_MAX)) (PreH28 : ((Zabs (gsize)) <= gcap)) (PreH29 : (same_sign old gsize )) (PreH30 : (0 <= rem)) (PreH31 : (rem <= UINT_MAX)) (PreH32 : (0 <= tv_val)) (PreH33 : (tv_val <= UINT_MAX)) (PreH34 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH35 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH36 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH37 : (((@Zlength Z) (vdata)) = 1)) (PreH38 : ((last (tdata) (1)) >= 1)) (PreH39 : (list_within_bound UINT_MOD tdata )) (PreH40 : (list_within_bound UINT_MOD vdata )) (PreH41 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH42 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH43 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH44 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH45 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "c" ) )) # Int  |-> cval)
  **  ((( &( "tu" ) )) # Ptr  |-> tu)
  **  ((( &( "tv" ) )) # Ptr  |-> tv)
  **  ((( &( "uz" ) )) # UInt64  |-> uz_v)
  **  ((( &( "vz" ) )) # UInt64  |-> vz_v)
  **  ((( &( "gz" ) )) # UInt64  |-> gz_v)
  **  ((( &( "gp" ) )) # Ptr  |-> gp)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0) + (Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0) ) > 0) ”
.

Definition mpz_gcd_partial_solve_wit_41_aux :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (rem: Z) (tv_val: Z) (tptr: Z) (tsize: Z) (tcap: Z) (tdata: (@list Z)) (vptr: Z) (vsize: Z) (vcap: Z) (vdata: (@list Z)) (gsize: Z) (gcap: Z) (gz_v: Z) (tu: Z) (tv: Z) (gp: Z) (g__mp_d: Z) (g__mp_alloc: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gp = g__mp_d)) (PreH4 : (gz_v >= 0)) (PreH5 : (tv_val > 0)) (PreH6 : (vsize = 1)) (PreH7 : (gcap >= 0)) (PreH8 : (gcap <= INT_MAX)) (PreH9 : ((Zabs (gsize)) <= gcap)) (PreH10 : (same_sign old gsize )) (PreH11 : (0 <= rem)) (PreH12 : (rem <= UINT_MAX)) (PreH13 : (0 <= tv_val)) (PreH14 : (tv_val <= UINT_MAX)) (PreH15 : (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem)) (PreH16 : (((@Znth Z) (0) (vdata) (0)) = tv_val)) (PreH17 : (((@Zlength Z) (tdata)) = (Zabs (tsize)))) (PreH18 : (((@Zlength Z) (vdata)) = 1)) (PreH19 : ((last (tdata) (1)) >= 1)) (PreH20 : (list_within_bound UINT_MOD tdata )) (PreH21 : (list_within_bound UINT_MOD vdata )) (PreH22 : ((list_to_Z (UINT_MOD) (tdata)) = rem)) (PreH23 : ((list_to_Z (UINT_MOD) (vdata)) = tv_val)) (PreH24 : (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v )) (PreH25 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) ))) (PreH26 : (g__mp_alloc = (Z.max (1) (gcap)))),
  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (0 <= (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0)) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0) <= UINT_MAX) ”
  &&  “ (0 <= (Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0)) ”
  &&  “ ((Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0) <= UINT_MAX) ”
  &&  “ (((Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) 0) + (Znth (0 - 0 ) ((@sublist Z) (0) (1) (vdata)) 0) ) > 0) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gp = g__mp_d) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tv_val > 0) ”
  &&  “ (vsize = 1) ”
  &&  “ (gcap >= 0) ”
  &&  “ (gcap <= INT_MAX) ”
  &&  “ ((Zabs (gsize)) <= gcap) ”
  &&  “ (same_sign old gsize ) ”
  &&  “ (0 <= rem) ”
  &&  “ (rem <= UINT_MAX) ”
  &&  “ (0 <= tv_val) ”
  &&  “ (tv_val <= UINT_MAX) ”
  &&  “ (((@Znth Z) (0) ((mpd_read0_data (tdata))) (0)) = rem) ”
  &&  “ (((@Znth Z) (0) (vdata) (0)) = tv_val) ”
  &&  “ (((@Zlength Z) (tdata)) = (Zabs (tsize))) ”
  &&  “ (((@Zlength Z) (vdata)) = 1) ”
  &&  “ ((last (tdata) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD tdata ) ”
  &&  “ (list_within_bound UINT_MOD vdata ) ”
  &&  “ ((list_to_Z (UINT_MOD) (tdata)) = rem) ”
  &&  “ ((list_to_Z (UINT_MOD) (vdata)) = tv_val) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (rem) (tv_val)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (rem) (tv_val)) )) ”
  &&  “ (g__mp_alloc = (Z.max (1) (gcap))) ”
  &&  (UIntArray.seg vptr 0 1 ((@sublist Z) (0) (1) (vdata)) )
  **  (UIntArray.seg tptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (tdata)))) )
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> g__mp_d)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> tsize)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> tcap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> tptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> gsize)
  **  ((&(((RE_const (g) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> g__mp_alloc)
  **  (UIntArray.seg tptr 1 (Zmax ((Zabs (tsize))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (tsize))) (1))) ((mpd_read0_data (tdata)))) )
  **  (UIntArray.undef_seg tptr (Zmax ((Zabs (tsize))) (1)) tcap )
  **  (UIntArray.undef_seg vptr 1 vcap )
  **  ((gp) # UInt  |->_)
  **  (UIntArray.undef_seg gp 1 (Z.max (1) (gcap)) )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_41 := mpz_gcd_partial_solve_wit_41_pure -> mpz_gcd_partial_solve_wit_41_aux.

Definition mpz_gcd_partial_solve_wit_42 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign odd size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 < 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd < tv_v)) (PreH7 : (retval_2 = (-1))) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (odd)) (Zabs (size)) )
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z tu tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu = tu) ”
  &&  “ (size <> 1) ”
  &&  “ (same_sign odd size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_2 < 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (odd < tv_v) ”
  &&  “ (retval_2 = (-1)) ”
  &&  “ (0 <= retval) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (tu_v = (odd * (Z.pow (2) (retval)) )) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z tu tv_v )
  **  (store_Z tv odd )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_43 :=
forall (old: Z) (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (tu_v: Z) (tv_v: Z) (gz_v: Z) (tu: Z) (tv: Z) (retval: Z) (odd: Z) (retval_2: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 1)) (PreH2 : (same_sign tv_v size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (retval_2 >= 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (odd > tv_v)) (PreH7 : (retval_2 = 1)) (PreH8 : (0 <= retval)) (PreH9 : (odd > 0)) (PreH10 : ((odd % ( 2 ) ) = 1)) (PreH11 : (tu_v = (odd * (Z.pow (2) (retval)) ))) (PreH12 : (tu <> 0)) (PreH13 : (tv <> 0)) (PreH14 : (gz_v >= 0)) (PreH15 : (tu_v > 0)) (PreH16 : (tv_v > 0)) (PreH17 : ((tv_v % ( 2 ) ) = 1)) (PreH18 : (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v )) (PreH19 : ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) ))),
  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (tv_v)) (Zabs (size)) )
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z tu odd )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu = tu) ”
  &&  “ (size <> 1) ”
  &&  “ (same_sign tv_v size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (retval_2 >= 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (odd > tv_v) ”
  &&  “ (retval_2 = 1) ”
  &&  “ (0 <= retval) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (tu_v = (odd * (Z.pow (2) (retval)) )) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (tu_v > 0) ”
  &&  “ (tv_v > 0) ”
  &&  “ ((tv_v % ( 2 ) ) = 1) ”
  &&  “ (mpz_mul_2exp_fits (Zgcd (tu_v) (tv_v)) gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = ((Z.pow (2) (gz_v)) * (Zgcd (tu_v) (tv_v)) )) ”
  &&  (store_Z tu odd )
  **  (store_Z tv tv_v )
  **  (store_Z g old )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_44 :=
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (g_odd: Z) (tu_final: Z) (tv_final: Z) (gz_v: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (mpz_mul_2exp_fits g_odd gz_v )) (PreH5 : ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) ))),
  (store_Z g g_odd )
  **  (store_Z tu tu_final )
  **  (store_Z tv tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  (store_Z tu tu_final )
  **  (store_Z g g_odd )
  **  (store_Z tv tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_45 :=
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (g_odd: Z) (tv_final: Z) (gz_v: Z) (tu: Z) (tv: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (mpz_mul_2exp_fits g_odd gz_v )) (PreH5 : ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) ))),
  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z g g_odd )
  **  (store_Z tv tv_final )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  (store_Z tv tv_final )
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z g g_odd )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_46 :=
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (g_odd: Z) (gz_v: Z) (tu: Z) (tv: Z) (size: Z) (cap: Z) (ptr: Z) (size_2: Z) (cap_2: Z) (ptr_2: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (mpz_mul_2exp_fits g_odd gz_v )) (PreH5 : ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) ))),
  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z g g_odd )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (tu) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (store_Z g g_odd )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_47 :=
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (g_odd: Z) (gz_v: Z) (tu: Z) (tv: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (mpz_mul_2exp_fits g_odd gz_v )) (PreH5 : ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) ))),
  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z g g_odd )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (tv) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z g g_odd )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Definition mpz_gcd_partial_solve_wit_48 :=
forall (zu: Z) (zv: Z) (g: Z) (u: Z) (v: Z) (g_odd: Z) (gz_v: Z) (tu: Z) (tv: Z)  (PreH1 : (tu <> 0)) (PreH2 : (tv <> 0)) (PreH3 : (gz_v >= 0)) (PreH4 : (mpz_mul_2exp_fits g_odd gz_v )) (PreH5 : ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) ))),
  (store_Z g g_odd )
  **  (store_Z u zu )
  **  (store_Z v zv )
|--
  “ (g = g) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ (tu <> 0) ”
  &&  “ (tv <> 0) ”
  &&  “ (gz_v >= 0) ”
  &&  “ (mpz_mul_2exp_fits g_odd gz_v ) ”
  &&  “ ((Zgcd (zu) (zv)) = (g_odd * (Z.pow (2) (gz_v)) )) ”
  &&  (store_Z g g_odd )
  **  (store_Z u zu )
  **  (store_Z v zv )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include mpz_tdiv_r_read0_Strategy_Correct.

Axiom proof_of_mpz_gcd_safety_wit_1 : mpz_gcd_safety_wit_1.
Axiom proof_of_mpz_gcd_safety_wit_2 : mpz_gcd_safety_wit_2.
Axiom proof_of_mpz_gcd_safety_wit_3 : mpz_gcd_safety_wit_3.
Axiom proof_of_mpz_gcd_safety_wit_4 : mpz_gcd_safety_wit_4.
Axiom proof_of_mpz_gcd_safety_wit_5 : mpz_gcd_safety_wit_5.
Axiom proof_of_mpz_gcd_safety_wit_6 : mpz_gcd_safety_wit_6.
Axiom proof_of_mpz_gcd_safety_wit_7 : mpz_gcd_safety_wit_7.
Axiom proof_of_mpz_gcd_safety_wit_8 : mpz_gcd_safety_wit_8.
Axiom proof_of_mpz_gcd_safety_wit_9 : mpz_gcd_safety_wit_9.
Axiom proof_of_mpz_gcd_safety_wit_10 : mpz_gcd_safety_wit_10.
Axiom proof_of_mpz_gcd_safety_wit_11 : mpz_gcd_safety_wit_11.
Axiom proof_of_mpz_gcd_safety_wit_12 : mpz_gcd_safety_wit_12.
Axiom proof_of_mpz_gcd_safety_wit_13 : mpz_gcd_safety_wit_13.
Axiom proof_of_mpz_gcd_safety_wit_14 : mpz_gcd_safety_wit_14.
Axiom proof_of_mpz_gcd_safety_wit_15 : mpz_gcd_safety_wit_15.
Axiom proof_of_mpz_gcd_safety_wit_16 : mpz_gcd_safety_wit_16.
Axiom proof_of_mpz_gcd_safety_wit_17 : mpz_gcd_safety_wit_17.
Axiom proof_of_mpz_gcd_safety_wit_18 : mpz_gcd_safety_wit_18.
Axiom proof_of_mpz_gcd_safety_wit_19 : mpz_gcd_safety_wit_19.
Axiom proof_of_mpz_gcd_safety_wit_20 : mpz_gcd_safety_wit_20.
Axiom proof_of_mpz_gcd_safety_wit_21 : mpz_gcd_safety_wit_21.
Axiom proof_of_mpz_gcd_safety_wit_22 : mpz_gcd_safety_wit_22.
Axiom proof_of_mpz_gcd_safety_wit_23 : mpz_gcd_safety_wit_23.
Axiom proof_of_mpz_gcd_entail_wit_1 : mpz_gcd_entail_wit_1.
Axiom proof_of_mpz_gcd_entail_wit_2_1 : mpz_gcd_entail_wit_2_1.
Axiom proof_of_mpz_gcd_entail_wit_2_2 : mpz_gcd_entail_wit_2_2.
Axiom proof_of_mpz_gcd_entail_wit_2_3 : mpz_gcd_entail_wit_2_3.
Axiom proof_of_mpz_gcd_entail_wit_2_4 : mpz_gcd_entail_wit_2_4.
Axiom proof_of_mpz_gcd_entail_wit_3 : mpz_gcd_entail_wit_3.
Axiom proof_of_mpz_gcd_entail_wit_4_1 : mpz_gcd_entail_wit_4_1.
Axiom proof_of_mpz_gcd_entail_wit_4_2 : mpz_gcd_entail_wit_4_2.
Axiom proof_of_mpz_gcd_entail_wit_5 : mpz_gcd_entail_wit_5.
Axiom proof_of_mpz_gcd_entail_wit_6 : mpz_gcd_entail_wit_6.
Axiom proof_of_mpz_gcd_entail_wit_7 : mpz_gcd_entail_wit_7.
Axiom proof_of_mpz_gcd_entail_wit_8_1 : mpz_gcd_entail_wit_8_1.
Axiom proof_of_mpz_gcd_entail_wit_8_2 : mpz_gcd_entail_wit_8_2.
Axiom proof_of_mpz_gcd_entail_wit_9_1 : mpz_gcd_entail_wit_9_1.
Axiom proof_of_mpz_gcd_entail_wit_9_2 : mpz_gcd_entail_wit_9_2.
Axiom proof_of_mpz_gcd_entail_wit_9_3 : mpz_gcd_entail_wit_9_3.
Axiom proof_of_mpz_gcd_entail_wit_9_4 : mpz_gcd_entail_wit_9_4.
Axiom proof_of_mpz_gcd_entail_wit_9_5 : mpz_gcd_entail_wit_9_5.
Axiom proof_of_mpz_gcd_entail_wit_9_6 : mpz_gcd_entail_wit_9_6.
Axiom proof_of_mpz_gcd_entail_wit_9_7 : mpz_gcd_entail_wit_9_7.
Axiom proof_of_mpz_gcd_return_wit_1 : mpz_gcd_return_wit_1.
Axiom proof_of_mpz_gcd_return_wit_2 : mpz_gcd_return_wit_2.
Axiom proof_of_mpz_gcd_return_wit_3 : mpz_gcd_return_wit_3.
Axiom proof_of_mpz_gcd_partial_solve_wit_1 : mpz_gcd_partial_solve_wit_1.
Axiom proof_of_mpz_gcd_partial_solve_wit_2 : mpz_gcd_partial_solve_wit_2.
Axiom proof_of_mpz_gcd_partial_solve_wit_3 : mpz_gcd_partial_solve_wit_3.
Axiom proof_of_mpz_gcd_partial_solve_wit_4 : mpz_gcd_partial_solve_wit_4.
Axiom proof_of_mpz_gcd_partial_solve_wit_5 : mpz_gcd_partial_solve_wit_5.
Axiom proof_of_mpz_gcd_partial_solve_wit_6 : mpz_gcd_partial_solve_wit_6.
Axiom proof_of_mpz_gcd_partial_solve_wit_7 : mpz_gcd_partial_solve_wit_7.
Axiom proof_of_mpz_gcd_partial_solve_wit_8 : mpz_gcd_partial_solve_wit_8.
Axiom proof_of_mpz_gcd_partial_solve_wit_9 : mpz_gcd_partial_solve_wit_9.
Axiom proof_of_mpz_gcd_partial_solve_wit_10 : mpz_gcd_partial_solve_wit_10.
Axiom proof_of_mpz_gcd_partial_solve_wit_11 : mpz_gcd_partial_solve_wit_11.
Axiom proof_of_mpz_gcd_partial_solve_wit_12 : mpz_gcd_partial_solve_wit_12.
Axiom proof_of_mpz_gcd_partial_solve_wit_13 : mpz_gcd_partial_solve_wit_13.
Axiom proof_of_mpz_gcd_partial_solve_wit_14 : mpz_gcd_partial_solve_wit_14.
Axiom proof_of_mpz_gcd_partial_solve_wit_15 : mpz_gcd_partial_solve_wit_15.
Axiom proof_of_mpz_gcd_partial_solve_wit_16 : mpz_gcd_partial_solve_wit_16.
Axiom proof_of_mpz_gcd_partial_solve_wit_17 : mpz_gcd_partial_solve_wit_17.
Axiom proof_of_mpz_gcd_partial_solve_wit_18 : mpz_gcd_partial_solve_wit_18.
Axiom proof_of_mpz_gcd_partial_solve_wit_19 : mpz_gcd_partial_solve_wit_19.
Axiom proof_of_mpz_gcd_partial_solve_wit_20 : mpz_gcd_partial_solve_wit_20.
Axiom proof_of_mpz_gcd_partial_solve_wit_21 : mpz_gcd_partial_solve_wit_21.
Axiom proof_of_mpz_gcd_partial_solve_wit_22 : mpz_gcd_partial_solve_wit_22.
Axiom proof_of_mpz_gcd_partial_solve_wit_23 : mpz_gcd_partial_solve_wit_23.
Axiom proof_of_mpz_gcd_partial_solve_wit_24 : mpz_gcd_partial_solve_wit_24.
Axiom proof_of_mpz_gcd_partial_solve_wit_25 : mpz_gcd_partial_solve_wit_25.
Axiom proof_of_mpz_gcd_partial_solve_wit_26 : mpz_gcd_partial_solve_wit_26.
Axiom proof_of_mpz_gcd_partial_solve_wit_27 : mpz_gcd_partial_solve_wit_27.
Axiom proof_of_mpz_gcd_partial_solve_wit_28 : mpz_gcd_partial_solve_wit_28.
Axiom proof_of_mpz_gcd_partial_solve_wit_29 : mpz_gcd_partial_solve_wit_29.
Axiom proof_of_mpz_gcd_partial_solve_wit_30 : mpz_gcd_partial_solve_wit_30.
Axiom proof_of_mpz_gcd_partial_solve_wit_31 : mpz_gcd_partial_solve_wit_31.
Axiom proof_of_mpz_gcd_partial_solve_wit_32 : mpz_gcd_partial_solve_wit_32.
Axiom proof_of_mpz_gcd_partial_solve_wit_33 : mpz_gcd_partial_solve_wit_33.
Axiom proof_of_mpz_gcd_partial_solve_wit_34 : mpz_gcd_partial_solve_wit_34.
Axiom proof_of_mpz_gcd_partial_solve_wit_35 : mpz_gcd_partial_solve_wit_35.
Axiom proof_of_mpz_gcd_partial_solve_wit_36 : mpz_gcd_partial_solve_wit_36.
Axiom proof_of_mpz_gcd_partial_solve_wit_37 : mpz_gcd_partial_solve_wit_37.
Axiom proof_of_mpz_gcd_partial_solve_wit_38 : mpz_gcd_partial_solve_wit_38.
Axiom proof_of_mpz_gcd_partial_solve_wit_39 : mpz_gcd_partial_solve_wit_39.
Axiom proof_of_mpz_gcd_partial_solve_wit_40 : mpz_gcd_partial_solve_wit_40.
Axiom proof_of_mpz_gcd_partial_solve_wit_41_pure : mpz_gcd_partial_solve_wit_41_pure.
Axiom proof_of_mpz_gcd_partial_solve_wit_41 : mpz_gcd_partial_solve_wit_41.
Axiom proof_of_mpz_gcd_partial_solve_wit_42 : mpz_gcd_partial_solve_wit_42.
Axiom proof_of_mpz_gcd_partial_solve_wit_43 : mpz_gcd_partial_solve_wit_43.
Axiom proof_of_mpz_gcd_partial_solve_wit_44 : mpz_gcd_partial_solve_wit_44.
Axiom proof_of_mpz_gcd_partial_solve_wit_45 : mpz_gcd_partial_solve_wit_45.
Axiom proof_of_mpz_gcd_partial_solve_wit_46 : mpz_gcd_partial_solve_wit_46.
Axiom proof_of_mpz_gcd_partial_solve_wit_47 : mpz_gcd_partial_solve_wit_47.
Axiom proof_of_mpz_gcd_partial_solve_wit_48 : mpz_gcd_partial_solve_wit_48.

End VC_Correct.
