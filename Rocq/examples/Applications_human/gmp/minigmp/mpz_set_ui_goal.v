From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_set_ui_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_set_ui_c_program_spec.
Import mpz_set_ui_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_set_ui -----*)

Definition mpz_set_ui_safety_wit_1 :=
forall (old: Z) (x0: Z) (r: Z) (x: Z)  (PreH1 : (x = x0)) (PreH2 : (0 <= x0)),
  ((( &( "LOCAL_GMP_LIMB_BITS" ) )) # Int  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # UInt  |-> x)
  **  (store_Z r old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_set_ui_safety_wit_2 :=
forall (old: Z) (x0: Z) (r: Z) (x: Z)  (PreH1 : (x > 0)) (PreH2 : (x = x0)) (PreH3 : (0 <= x0)),
  ((( &( "LOCAL_GMP_LIMB_BITS" ) )) # Int  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # UInt  |-> x)
  **  (store_Z r old )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_set_ui_safety_wit_3 :=
forall (old: Z) (x0: Z) (r: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (x > 0)) (PreH2 : (x = x0)) (PreH3 : (same_sign old size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (cap >= 0)) (PreH6 : (cap <= INT_MAX)) (PreH7 : ((Zabs (1)) <= (Z.max (1) (cap)))),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "LOCAL_GMP_LIMB_BITS" ) )) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.undef_full ptr cap )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_set_ui_safety_wit_4 :=
forall (x0: Z) (r: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (cap_new = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (cap_new >= 1)) (PreH5 : (cap_new <= INT_MAX)),
  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "rp" ) )) # Ptr  |-> rp_p_v)
  **  ((( &( "LOCAL_GMP_LIMB_BITS" ) )) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
  **  (UIntArray.undef_seg rp_p_v 0 1 )
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_set_ui_safety_wit_5 :=
forall (x0: Z) (r: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (cap_new = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (cap_new >= 1)) (PreH5 : (cap_new <= INT_MAX)),
  (((rp_p_v + (0 * sizeof(UINT)))) # UInt  |-> x)
  **  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "rp" ) )) # Ptr  |-> rp_p_v)
  **  ((( &( "LOCAL_GMP_LIMB_BITS" ) )) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpz_set_ui_safety_wit_6 :=
forall (x0: Z) (r: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (cap_new = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (cap_new >= 1)) (PreH5 : (cap_new <= INT_MAX)),
  (((rp_p_v + (0 * sizeof(UINT)))) # UInt  |-> x)
  **  ((( &( "x" ) )) # UInt  |-> x)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "rp" ) )) # Ptr  |-> rp_p_v)
  **  ((( &( "LOCAL_GMP_LIMB_BITS" ) )) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpz_set_ui_safety_wit_7 :=
forall (old: Z) (x0: Z) (r: Z) (x: Z)  (PreH1 : (x <= 0)) (PreH2 : (x = x0)) (PreH3 : (0 <= x0)),
  ((( &( "LOCAL_GMP_LIMB_BITS" ) )) # Int  |->_)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # UInt  |-> x)
  **  (store_Z r old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_set_ui_entail_wit_1 :=
(
forall (old: Z) (x0: Z) (r: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign old size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (x > 0)) (PreH4 : (x = x0)) (PreH5 : (0 <= x0)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (x > 0) ”
  &&  “ (x = x0) ”
  &&  “ (same_sign old size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (cap_2 >= 0) ”
  &&  “ (cap_2 <= INT_MAX) ”
  &&  “ ((Zabs (1)) <= (Z.max (1) (cap_2))) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (UIntArray.undef_full ptr_2 cap_2 )
) \/
(
forall (old: Z) (x0: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign old size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (x > 0)) (PreH4 : (x = x0)) (PreH5 : (0 <= x0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
|--
  EX (size_2: Z) ,
  “ (x > 0) ”
  &&  “ (x = x0) ”
  &&  “ (same_sign old size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (1)) <= (Z.max (1) (cap))) ”
  &&  (UIntArray.undef_full ptr cap )
).

Definition mpz_set_ui_entail_wit_2 :=
(
forall (old: Z) (x0: Z) (r: Z) (x: Z) (size: Z) (cap: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (same_sign old size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (1)) <= (Z.max (1) (cap)))),
  (UIntArray.undef_full retval (Z.max (1) (cap)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
|--
  EX (cap_new: Z) ,
  “ (cap_new = (Z.max (1) (cap))) ”
  &&  “ (x > 0) ”
  &&  “ (x = x0) ”
  &&  “ (cap_new >= 1) ”
  &&  “ (cap_new <= INT_MAX) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  (UIntArray.undef_seg retval 0 1 )
  **  (UIntArray.undef_seg retval 1 cap_new )
) \/
(
forall (old: Z) (x0: Z) (x: Z) (size: Z) (cap: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (same_sign old size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (1)) <= (Z.max (1) (cap)))),
  (UIntArray.undef_full retval (Z.max (1) (cap)) )
|--
  “ (z__mp_alloc <= INT_MAX) ”
  &&  “ (z__mp_alloc >= 1) ”
  &&  (UIntArray.undef_seg retval 0 1 )
  **  (UIntArray.undef_seg retval 1 (Z.max (1) (cap)) )
).

Definition mpz_set_ui_entail_wit_2_split_goal_1 :=
forall (old: Z) (x0: Z) (x: Z) (size: Z) (cap: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (same_sign old size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (1)) <= (Z.max (1) (cap)))),
  (UIntArray.undef_full retval (Z.max (1) (cap)) )
|--
  “ (z__mp_alloc <= INT_MAX) ”
.

Definition mpz_set_ui_entail_wit_2_split_goal_2 :=
forall (old: Z) (x0: Z) (x: Z) (size: Z) (cap: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (same_sign old size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (1)) <= (Z.max (1) (cap)))),
  (UIntArray.undef_full retval (Z.max (1) (cap)) )
|--
  “ (z__mp_alloc >= 1) ”
.

Definition mpz_set_ui_entail_wit_2_split_goal_spatial :=
forall (old: Z) (x0: Z) (x: Z) (size: Z) (cap: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (same_sign old size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (1)) <= (Z.max (1) (cap)))),
  (UIntArray.undef_full retval (Z.max (1) (cap)) )
|--
  (UIntArray.undef_seg retval 0 1 )
  **  (UIntArray.undef_seg retval 1 (Z.max (1) (cap)) )
.

Definition mpz_set_ui_return_wit_1 :=
(
forall (x0: Z) (r: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (cap_new = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (cap_new >= 1)) (PreH5 : (cap_new <= INT_MAX)),
  (((rp_p_v + (0 * sizeof(UINT)))) # UInt  |-> x)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  (store_Z r x0 )
) \/
(
forall (x0: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (x <= UINT_MAX)) (PreH2 : (x >= 0)) (PreH3 : (cap_new = (Z.max (1) (cap)))) (PreH4 : (x > 0)) (PreH5 : (x = x0)) (PreH6 : (cap_new >= 1)) (PreH7 : (cap_new <= INT_MAX)),
  (((rp_p_v + (0 * sizeof(UINT)))) # UInt  |-> x)
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  “ ((Zabs (1)) <= cap_new) ”
  &&  “ (same_sign x0 1 ) ”
  &&  (UIntArray.undef_seg rp_p_v (Zabs (1)) cap_new )
  **  (mpd_store_Z_compact UINT_MOD rp_p_v (Zabs (x0)) (Zabs (1)) )
).

Definition mpz_set_ui_return_wit_1_split_goal_1 :=
forall (x0: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (x <= UINT_MAX)) (PreH2 : (x >= 0)) (PreH3 : (cap_new = (Z.max (1) (cap)))) (PreH4 : (x > 0)) (PreH5 : (x = x0)) (PreH6 : (cap_new >= 1)) (PreH7 : (cap_new <= INT_MAX)),
  (((rp_p_v + (0 * sizeof(UINT)))) # UInt  |-> x)
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  “ ((Zabs (1)) <= cap_new) ”
.

Definition mpz_set_ui_return_wit_1_split_goal_2 :=
forall (x0: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (x <= UINT_MAX)) (PreH2 : (x >= 0)) (PreH3 : (cap_new = (Z.max (1) (cap)))) (PreH4 : (x > 0)) (PreH5 : (x = x0)) (PreH6 : (cap_new >= 1)) (PreH7 : (cap_new <= INT_MAX)),
  (((rp_p_v + (0 * sizeof(UINT)))) # UInt  |-> x)
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  “ (same_sign x0 1 ) ”
.

Definition mpz_set_ui_return_wit_1_split_goal_spatial :=
forall (x0: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (x <= UINT_MAX)) (PreH2 : (x >= 0)) (PreH3 : (cap_new = (Z.max (1) (cap)))) (PreH4 : (x > 0)) (PreH5 : (x = x0)) (PreH6 : (cap_new >= 1)) (PreH7 : (cap_new <= INT_MAX)),
  (((rp_p_v + (0 * sizeof(UINT)))) # UInt  |-> x)
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  (UIntArray.undef_seg rp_p_v (Zabs (1)) cap_new )
  **  (mpd_store_Z_compact UINT_MOD rp_p_v (Zabs (x0)) (Zabs (1)) )
.

Definition mpz_set_ui_return_wit_2 :=
(
forall (old: Z) (x0: Z) (r: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign old size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (x <= 0)) (PreH4 : (x = x0)) (PreH5 : (0 <= x0)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  (store_Z r x0 )
) \/
(
forall (old: Z) (x0: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign old size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (x <= 0)) (PreH4 : (x = x0)) (PreH5 : (0 <= x0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
|--
  “ ((Zabs (0)) <= cap) ”
  &&  “ (same_sign x0 0 ) ”
  &&  (UIntArray.undef_seg ptr (Zabs (0)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (x0)) (Zabs (0)) )
).

Definition mpz_set_ui_return_wit_2_split_goal_1 :=
forall (old: Z) (x0: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign old size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (x <= 0)) (PreH4 : (x = x0)) (PreH5 : (0 <= x0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
|--
  “ ((Zabs (0)) <= cap) ”
.

Definition mpz_set_ui_return_wit_2_split_goal_2 :=
forall (old: Z) (x0: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign old size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (x <= 0)) (PreH4 : (x = x0)) (PreH5 : (0 <= x0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
|--
  “ (same_sign x0 0 ) ”
.

Definition mpz_set_ui_return_wit_2_split_goal_spatial :=
forall (old: Z) (x0: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign old size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (x <= 0)) (PreH4 : (x = x0)) (PreH5 : (0 <= x0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
|--
  (UIntArray.undef_seg ptr (Zabs (0)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (x0)) (Zabs (0)) )
.

Definition mpz_set_ui_partial_solve_wit_1 :=
forall (old: Z) (x0: Z) (r: Z) (x: Z)  (PreH1 : (x > 0)) (PreH2 : (x = x0)) (PreH3 : (0 <= x0)),
  (store_Z r old )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign old size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (x > 0) ”
  &&  “ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_set_ui_partial_solve_wit_2 :=
forall (old: Z) (x0: Z) (r: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (x > 0)) (PreH2 : (x = x0)) (PreH3 : (same_sign old size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (cap >= 0)) (PreH6 : (cap <= INT_MAX)) (PreH7 : ((Zabs (1)) <= (Z.max (1) (cap)))),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.undef_full ptr cap )
|--
  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (1 >= 0) ”
  &&  “ (1 <= INT_MAX) ”
  &&  “ ((Zabs (1)) <= (Z.max (1) (cap))) ”
  &&  “ (x > 0) ”
  &&  “ (x = x0) ”
  &&  “ (same_sign old size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (1)) <= (Z.max (1) (cap))) ”
  &&  (UIntArray.undef_full ptr cap )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_set_ui_partial_solve_wit_3 :=
forall (x0: Z) (r: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (cap_new = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (cap_new >= 1)) (PreH5 : (cap_new <= INT_MAX)),
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
  **  (UIntArray.undef_seg rp_p_v 0 1 )
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  “ (cap_new = (Z.max (1) (cap))) ”
  &&  “ (x > 0) ”
  &&  “ (x = x0) ”
  &&  “ (cap_new >= 1) ”
  &&  “ (cap_new <= INT_MAX) ”
  &&  (((rp_p_v + (0 * sizeof(UINT)))) # UInt  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
.

Definition mpz_set_ui_partial_solve_wit_4 :=
forall (old: Z) (x0: Z) (r: Z) (x: Z)  (PreH1 : (x <= 0)) (PreH2 : (x = x0)) (PreH3 : (0 <= x0)),
  (store_Z r old )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign old size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (x <= 0) ”
  &&  “ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_set_ui_safety_wit_1 : mpz_set_ui_safety_wit_1.
Axiom proof_of_mpz_set_ui_safety_wit_2 : mpz_set_ui_safety_wit_2.
Axiom proof_of_mpz_set_ui_safety_wit_3 : mpz_set_ui_safety_wit_3.
Axiom proof_of_mpz_set_ui_safety_wit_4 : mpz_set_ui_safety_wit_4.
Axiom proof_of_mpz_set_ui_safety_wit_5 : mpz_set_ui_safety_wit_5.
Axiom proof_of_mpz_set_ui_safety_wit_6 : mpz_set_ui_safety_wit_6.
Axiom proof_of_mpz_set_ui_safety_wit_7 : mpz_set_ui_safety_wit_7.
Axiom proof_of_mpz_set_ui_entail_wit_1 : mpz_set_ui_entail_wit_1.
Axiom proof_of_mpz_set_ui_entail_wit_2 : mpz_set_ui_entail_wit_2.
Axiom proof_of_mpz_set_ui_return_wit_1 : mpz_set_ui_return_wit_1.
Axiom proof_of_mpz_set_ui_return_wit_2 : mpz_set_ui_return_wit_2.
Axiom proof_of_mpz_set_ui_partial_solve_wit_1 : mpz_set_ui_partial_solve_wit_1.
Axiom proof_of_mpz_set_ui_partial_solve_wit_2 : mpz_set_ui_partial_solve_wit_2.
Axiom proof_of_mpz_set_ui_partial_solve_wit_3 : mpz_set_ui_partial_solve_wit_3.
Axiom proof_of_mpz_set_ui_partial_solve_wit_4 : mpz_set_ui_partial_solve_wit_4.

End VC_Correct.
