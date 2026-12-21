From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_cmp_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_cmp_c_program_spec.
Import mpz_cmp_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_cmp -----*)

Definition mpz_cmp_safety_wit_1 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size < b_size)) (PreH2 : (a_size <> b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  ((( &( "asize" ) )) # Int  |-> a_size)
  **  ((( &( "bsize" ) )) # Int  |-> b_size)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition mpz_cmp_safety_wit_2 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size < b_size)) (PreH2 : (a_size <> b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  ((( &( "asize" ) )) # Int  |-> a_size)
  **  ((( &( "bsize" ) )) # Int  |-> b_size)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_cmp_safety_wit_3 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size >= b_size)) (PreH2 : (a_size <> b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  ((( &( "asize" ) )) # Int  |-> a_size)
  **  ((( &( "bsize" ) )) # Int  |-> b_size)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_cmp_safety_wit_4 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size = b_size)) (PreH2 : (same_sign za a_size )) (PreH3 : ((Zabs (a_size)) <= acap)) (PreH4 : (same_sign zb b_size )) (PreH5 : ((Zabs (b_size)) <= bcap)),
  ((( &( "asize" ) )) # Int  |-> a_size)
  **  ((( &( "bsize" ) )) # Int  |-> b_size)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_cmp_safety_wit_5 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z)  (PreH1 : (asize = bsize)) (PreH2 : (asize < 0)) (PreH3 : (same_sign za asize )) (PreH4 : ((Zabs (asize)) <= acap)) (PreH5 : (same_sign zb bsize )) (PreH6 : ((Zabs (bsize)) <= bcap)),
  ((( &( "asize" ) )) # Int  |-> asize)
  **  ((( &( "bsize" ) )) # Int  |-> bsize)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (asize <> (INT_MIN)) ”
) \/
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z)  (PreH1 : (asize = bsize)) (PreH2 : (asize < 0)) (PreH3 : (same_sign za asize )) (PreH4 : ((Zabs (asize)) <= acap)) (PreH5 : (same_sign zb bsize )) (PreH6 : ((Zabs (bsize)) <= bcap)),
  ((( &( "asize" ) )) # Int  |-> asize)
  **  ((( &( "bsize" ) )) # Int  |-> bsize)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (asize <> (INT_MIN)) ”
).

Definition mpz_cmp_safety_wit_5_split_goal_1 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z)  (PreH1 : (asize = bsize)) (PreH2 : (asize < 0)) (PreH3 : (same_sign za asize )) (PreH4 : ((Zabs (asize)) <= acap)) (PreH5 : (same_sign zb bsize )) (PreH6 : ((Zabs (bsize)) <= bcap)),
  ((( &( "asize" ) )) # Int  |-> asize)
  **  ((( &( "bsize" ) )) # Int  |-> bsize)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (asize <> (INT_MIN)) ”
.

Definition mpz_cmp_entail_wit_1 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign zb size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign za size )) (PreH4 : ((Zabs (size)) <= cap)),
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
  EX (aptr: Z)  (acap: Z)  (bptr: Z)  (bcap: Z) ,
  “ (same_sign za size ) ”
  &&  “ ((Zabs (size)) <= acap) ”
  &&  “ (same_sign zb size_2 ) ”
  &&  “ ((Zabs (size_2)) <= bcap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (size)) )
  **  (UIntArray.undef_seg aptr (Zabs (size)) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (size_2)) )
  **  (UIntArray.undef_seg bptr (Zabs (size_2)) bcap )
.

Definition mpz_cmp_entail_wit_2 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size >= 0)) (PreH2 : (a_size = b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  EX (aptr_2: Z)  (acap_2: Z)  (bptr_2: Z)  (bcap_2: Z) ,
  “ (a_size = b_size) ”
  &&  “ (0 <= a_size) ”
  &&  “ (same_sign za a_size ) ”
  &&  “ ((Zabs (a_size)) <= acap_2) ”
  &&  “ (same_sign zb b_size ) ”
  &&  “ ((Zabs (b_size)) <= bcap_2) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap_2)
  **  (mpd_store_Z_compact UINT_MOD aptr_2 (Zabs (za)) a_size )
  **  (UIntArray.undef_seg aptr_2 a_size acap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap_2)
  **  (mpd_store_Z_compact UINT_MOD bptr_2 (Zabs (zb)) a_size )
  **  (UIntArray.undef_seg bptr_2 a_size bcap_2 )
) \/
(
forall (za: Z) (zb: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size >= 0)) (PreH2 : (a_size = b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) a_size )
  **  (UIntArray.undef_seg aptr a_size acap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) a_size )
  **  (UIntArray.undef_seg bptr a_size bcap )
).

Definition mpz_cmp_entail_wit_2_split_goal_spatial :=
forall (za: Z) (zb: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size >= 0)) (PreH2 : (a_size = b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) a_size )
  **  (UIntArray.undef_seg aptr a_size acap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) a_size )
  **  (UIntArray.undef_seg bptr a_size bcap )
.

Definition mpz_cmp_entail_wit_3 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size < 0)) (PreH2 : (a_size = b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  EX (aptr_2: Z)  (acap_2: Z)  (bptr_2: Z)  (bcap_2: Z) ,
  “ (a_size = b_size) ”
  &&  “ (a_size < 0) ”
  &&  “ (same_sign za a_size ) ”
  &&  “ ((Zabs (a_size)) <= acap_2) ”
  &&  “ (same_sign zb b_size ) ”
  &&  “ ((Zabs (b_size)) <= bcap_2) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr_2)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap_2)
  **  (mpd_store_Z_compact UINT_MOD aptr_2 (Zabs (za)) (-a_size) )
  **  (UIntArray.undef_seg aptr_2 (-a_size) acap_2 )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr_2)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap_2)
  **  (mpd_store_Z_compact UINT_MOD bptr_2 (Zabs (zb)) (-a_size) )
  **  (UIntArray.undef_seg bptr_2 (-a_size) bcap_2 )
) \/
(
forall (za: Z) (zb: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size < 0)) (PreH2 : (a_size = b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-a_size) )
  **  (UIntArray.undef_seg aptr (-a_size) acap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-a_size) )
  **  (UIntArray.undef_seg bptr (-a_size) bcap )
).

Definition mpz_cmp_entail_wit_3_split_goal_spatial :=
forall (za: Z) (zb: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size < 0)) (PreH2 : (a_size = b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-a_size) )
  **  (UIntArray.undef_seg aptr (-a_size) acap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-a_size) )
  **  (UIntArray.undef_seg bptr (-a_size) bcap )
.

Definition mpz_cmp_return_wit_1 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) < (Zabs (za)))) (PreH2 : (retval = (-1))) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (za < zb) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) < (Zabs (za)))) (PreH2 : (retval = (-1))) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (za < zb) ”
  &&  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
).

Definition mpz_cmp_return_wit_1_split_goal_1 :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) < (Zabs (za)))) (PreH2 : (retval = (-1))) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (za < zb) ”
.

Definition mpz_cmp_return_wit_1_split_goal_spatial :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) < (Zabs (za)))) (PreH2 : (retval = (-1))) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
.

Definition mpz_cmp_return_wit_2 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) = (Zabs (za)))) (PreH2 : (retval = 0)) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (za = zb) ”
  &&  “ (retval = 0) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) = (Zabs (za)))) (PreH2 : (retval = 0)) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (za = zb) ”
  &&  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
).

Definition mpz_cmp_return_wit_2_split_goal_1 :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) = (Zabs (za)))) (PreH2 : (retval = 0)) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (za = zb) ”
.

Definition mpz_cmp_return_wit_2_split_goal_spatial :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) = (Zabs (za)))) (PreH2 : (retval = 0)) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
.

Definition mpz_cmp_return_wit_3 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) > (Zabs (za)))) (PreH2 : (retval = 1)) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (za > zb) ”
  &&  “ (retval = 1) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) > (Zabs (za)))) (PreH2 : (retval = 1)) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (za > zb) ”
  &&  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
).

Definition mpz_cmp_return_wit_3_split_goal_1 :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) > (Zabs (za)))) (PreH2 : (retval = 1)) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (za > zb) ”
.

Definition mpz_cmp_return_wit_3_split_goal_spatial :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (zb)) > (Zabs (za)))) (PreH2 : (retval = 1)) (PreH3 : (asize = bsize)) (PreH4 : (asize < 0)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
.

Definition mpz_cmp_return_wit_4 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) < (Zabs (zb)))) (PreH2 : (retval = (-1))) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (UIntArray.undef_seg aptr asize acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (za < zb) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) < (Zabs (zb)))) (PreH2 : (retval = (-1))) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (za < zb) ”
  &&  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
).

Definition mpz_cmp_return_wit_4_split_goal_1 :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) < (Zabs (zb)))) (PreH2 : (retval = (-1))) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (za < zb) ”
.

Definition mpz_cmp_return_wit_4_split_goal_spatial :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) < (Zabs (zb)))) (PreH2 : (retval = (-1))) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
.

Definition mpz_cmp_return_wit_5 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) = (Zabs (zb)))) (PreH2 : (retval = 0)) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (UIntArray.undef_seg aptr asize acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (za = zb) ”
  &&  “ (retval = 0) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) = (Zabs (zb)))) (PreH2 : (retval = 0)) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (za = zb) ”
  &&  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
).

Definition mpz_cmp_return_wit_5_split_goal_1 :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) = (Zabs (zb)))) (PreH2 : (retval = 0)) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (za = zb) ”
.

Definition mpz_cmp_return_wit_5_split_goal_spatial :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) = (Zabs (zb)))) (PreH2 : (retval = 0)) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
.

Definition mpz_cmp_return_wit_6 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) > (Zabs (zb)))) (PreH2 : (retval = 1)) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (UIntArray.undef_seg aptr asize acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (za > zb) ”
  &&  “ (retval = 1) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) > (Zabs (zb)))) (PreH2 : (retval = 1)) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (za > zb) ”
  &&  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
).

Definition mpz_cmp_return_wit_6_split_goal_1 :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) > (Zabs (zb)))) (PreH2 : (retval = 1)) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (za > zb) ”
.

Definition mpz_cmp_return_wit_6_split_goal_spatial :=
forall (za: Z) (zb: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z) (retval: Z)  (PreH1 : ((Zabs (za)) > (Zabs (zb)))) (PreH2 : (retval = 1)) (PreH3 : (asize = bsize)) (PreH4 : (0 <= asize)) (PreH5 : (same_sign za asize )) (PreH6 : ((Zabs (asize)) <= acap)) (PreH7 : (same_sign zb bsize )) (PreH8 : ((Zabs (bsize)) <= bcap)),
  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  (UIntArray.undef_seg bptr (Zabs (bsize)) bcap )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (bsize)) )
  **  (UIntArray.undef_seg aptr (Zabs (asize)) acap )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (asize)) )
.

Definition mpz_cmp_return_wit_7 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size < b_size)) (PreH2 : (a_size <> b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  “ (za < zb) ”
  &&  “ ((-1) = (-1)) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (a_size: Z) (acap: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size < b_size)) (PreH2 : (a_size <> b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  TT && emp 
|--
  “ (za < zb) ”
  &&  emp
).

Definition mpz_cmp_return_wit_7_split_goal_1 :=
forall (za: Z) (zb: Z) (a_size: Z) (acap: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size < b_size)) (PreH2 : (a_size <> b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  (za < zb)
.

Definition mpz_cmp_return_wit_8 :=
(
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (a_size: Z) (acap: Z) (bptr: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size >= b_size)) (PreH2 : (a_size <> b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> a_size)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (Zabs (a_size)) )
  **  (UIntArray.undef_seg aptr (Zabs (a_size)) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> b_size)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (Zabs (b_size)) )
  **  (UIntArray.undef_seg bptr (Zabs (b_size)) bcap )
|--
  “ (za > zb) ”
  &&  “ (1 = 1) ”
  &&  (store_Z a za )
  **  (store_Z b zb )
) \/
(
forall (za: Z) (zb: Z) (a_size: Z) (acap: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size >= b_size)) (PreH2 : (a_size <> b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  TT && emp 
|--
  “ (za > zb) ”
  &&  emp
).

Definition mpz_cmp_return_wit_8_split_goal_1 :=
forall (za: Z) (zb: Z) (a_size: Z) (acap: Z) (b_size: Z) (bcap: Z)  (PreH1 : (a_size >= b_size)) (PreH2 : (a_size <> b_size)) (PreH3 : (same_sign za a_size )) (PreH4 : ((Zabs (a_size)) <= acap)) (PreH5 : (same_sign zb b_size )) (PreH6 : ((Zabs (b_size)) <= bcap)),
  (za > zb)
.

Definition mpz_cmp_partial_solve_wit_1 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) ,
  (store_Z a za )
  **  (store_Z b zb )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign za size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (za)) (Zabs (size)) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z b zb )
.

Definition mpz_cmp_partial_solve_wit_2 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign za size )) (PreH2 : ((Zabs (size)) <= cap)),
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

Definition mpz_cmp_partial_solve_wit_3 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z)  (PreH1 : (asize = bsize)) (PreH2 : (0 <= asize)) (PreH3 : (same_sign za asize )) (PreH4 : ((Zabs (asize)) <= acap)) (PreH5 : (same_sign zb bsize )) (PreH6 : ((Zabs (bsize)) <= bcap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (UIntArray.undef_seg aptr asize acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  (UIntArray.undef_seg bptr asize bcap )
|--
  “ (0 <= asize) ”
  &&  “ (asize = bsize) ”
  &&  “ (0 <= asize) ”
  &&  “ (same_sign za asize ) ”
  &&  “ ((Zabs (asize)) <= acap) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) asize )
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) asize )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (UIntArray.undef_seg aptr asize acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg bptr asize bcap )
.

Definition mpz_cmp_partial_solve_wit_4 :=
forall (za: Z) (zb: Z) (a: Z) (b: Z) (aptr: Z) (acap: Z) (bptr: Z) (bcap: Z) (asize: Z) (bsize: Z)  (PreH1 : (asize = bsize)) (PreH2 : (asize < 0)) (PreH3 : (same_sign za asize )) (PreH4 : ((Zabs (asize)) <= acap)) (PreH5 : (same_sign zb bsize )) (PreH6 : ((Zabs (bsize)) <= bcap)),
  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (UIntArray.undef_seg bptr (-asize) bcap )
|--
  “ (0 <= (-asize)) ”
  &&  “ (asize = bsize) ”
  &&  “ (asize < 0) ”
  &&  “ (same_sign za asize ) ”
  &&  “ ((Zabs (asize)) <= acap) ”
  &&  “ (same_sign zb bsize ) ”
  &&  “ ((Zabs (bsize)) <= bcap) ”
  &&  (mpd_store_Z_compact UINT_MOD bptr (Zabs (zb)) (-asize) )
  **  (mpd_store_Z_compact UINT_MOD aptr (Zabs (za)) (-asize) )
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> aptr)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> asize)
  **  ((&(((RE_const (a) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> acap)
  **  (UIntArray.undef_seg aptr (-asize) acap )
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> bptr)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> bsize)
  **  ((&(((RE_const (b) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> bcap)
  **  (UIntArray.undef_seg bptr (-asize) bcap )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_cmp_safety_wit_1 : mpz_cmp_safety_wit_1.
Axiom proof_of_mpz_cmp_safety_wit_2 : mpz_cmp_safety_wit_2.
Axiom proof_of_mpz_cmp_safety_wit_3 : mpz_cmp_safety_wit_3.
Axiom proof_of_mpz_cmp_safety_wit_4 : mpz_cmp_safety_wit_4.
Axiom proof_of_mpz_cmp_safety_wit_5 : mpz_cmp_safety_wit_5.
Axiom proof_of_mpz_cmp_entail_wit_1 : mpz_cmp_entail_wit_1.
Axiom proof_of_mpz_cmp_entail_wit_2 : mpz_cmp_entail_wit_2.
Axiom proof_of_mpz_cmp_entail_wit_3 : mpz_cmp_entail_wit_3.
Axiom proof_of_mpz_cmp_return_wit_1 : mpz_cmp_return_wit_1.
Axiom proof_of_mpz_cmp_return_wit_2 : mpz_cmp_return_wit_2.
Axiom proof_of_mpz_cmp_return_wit_3 : mpz_cmp_return_wit_3.
Axiom proof_of_mpz_cmp_return_wit_4 : mpz_cmp_return_wit_4.
Axiom proof_of_mpz_cmp_return_wit_5 : mpz_cmp_return_wit_5.
Axiom proof_of_mpz_cmp_return_wit_6 : mpz_cmp_return_wit_6.
Axiom proof_of_mpz_cmp_return_wit_7 : mpz_cmp_return_wit_7.
Axiom proof_of_mpz_cmp_return_wit_8 : mpz_cmp_return_wit_8.
Axiom proof_of_mpz_cmp_partial_solve_wit_1 : mpz_cmp_partial_solve_wit_1.
Axiom proof_of_mpz_cmp_partial_solve_wit_2 : mpz_cmp_partial_solve_wit_2.
Axiom proof_of_mpz_cmp_partial_solve_wit_3 : mpz_cmp_partial_solve_wit_3.
Axiom proof_of_mpz_cmp_partial_solve_wit_4 : mpz_cmp_partial_solve_wit_4.

End VC_Correct.
