From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_q_2exp_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_q_2exp_c_program_spec.
Import mpz_tdiv_q_2exp_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

(*----- Function mpz_div_q_2exp -----*)

Definition mpz_div_q_2exp_safety_wit_1 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (q = u)) (PreH2 : (mode = 2)) (PreH3 : (bit_index >= 0)) (PreH4 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |->_)
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_2 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (cap >= 0)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |->_)
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_3 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (cap >= 0)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |->_)
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (32 <> 0) ”
.

Definition mpz_div_q_2exp_safety_wit_4 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (cap >= 0)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |->_)
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpz_div_q_2exp_safety_wit_5 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (size <> 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (size <> 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
).

Definition mpz_div_q_2exp_safety_wit_5_split_goal_1 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (size <> 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= INT_MAX) ”
.

Definition mpz_div_q_2exp_safety_wit_5_split_goal_2 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (size <> 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((INT_MIN) <= (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
.

Definition mpz_div_q_2exp_safety_wit_6 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (size <> 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (32 <> 0) ”
.

Definition mpz_div_q_2exp_safety_wit_7 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (size <> 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpz_div_q_2exp_safety_wit_8 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (size <> 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_9 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size > 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (size <> 0)) (PreH4 : (q = u)) (PreH5 : (mode = 2)) (PreH6 : (bit_index >= 0)) (PreH7 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_div_q_2exp_safety_wit_10 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size <= 0)) (PreH2 : (retval = (Zabs (size)))) (PreH3 : (size <> 0)) (PreH4 : (q = u)) (PreH5 : (mode = 2)) (PreH6 : (bit_index >= 0)) (PreH7 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH8 : ((Zabs (size)) <= cap)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_11 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (mode = 1)) (PreH2 : (size > 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (size <> 0)) (PreH5 : (q = u)) (PreH6 : (mode = 2)) (PreH7 : (bit_index >= 0)) (PreH8 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (cap >= 0)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ False ”
.

Definition mpz_div_q_2exp_safety_wit_12 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (mode = 0)) (PreH2 : (size <= 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (size <> 0)) (PreH5 : (q = u)) (PreH6 : (mode = 2)) (PreH7 : (bit_index >= 0)) (PreH8 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (cap >= 0)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ False ”
.

Definition mpz_div_q_2exp_safety_wit_13 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (mode <> 1)) (PreH2 : (size > 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (size <> 0)) (PreH5 : (q = u)) (PreH6 : (mode = 2)) (PreH7 : (bit_index >= 0)) (PreH8 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (cap >= 0)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_14 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (mode <> 0)) (PreH2 : (size <= 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (size <> 0)) (PreH5 : (q = u)) (PreH6 : (mode = 2)) (PreH7 : (bit_index >= 0)) (PreH8 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (cap >= 0)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_15 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (mode <> 1)) (PreH2 : (size > 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (size <> 0)) (PreH5 : (q = u)) (PreH6 : (mode = 2)) (PreH7 : (bit_index >= 0)) (PreH8 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (cap >= 0)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_16 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (mode <> 0)) (PreH2 : (size <= 0)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (size <> 0)) (PreH5 : (q = u)) (PreH6 : (mode = 2)) (PreH7 : (bit_index >= 0)) (PreH8 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH9 : ((Zabs (size)) <= cap)) (PreH10 : (cap >= 0)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_17 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH2 : (mode <> 1)) (PreH3 : (size > 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_18 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH2 : (mode <> 0)) (PreH3 : (size <= 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_19 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (q = u)) (PreH2 : (mode = 2)) (PreH3 : (bit_index >= 0)) (PreH4 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH5 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH6 : (bit_index_2 >= 0)) (PreH7 : (bit_index_2 < 32)) (PreH8 : (un <> 0)) (PreH9 : ((Zabs (un)) <= cap)) (PreH10 : (cap >= 0)) (PreH11 : (cap <= INT_MAX)) (PreH12 : (same_sign z un )) (PreH13 : (adjust = 0)) (PreH14 : (limb_cnt = (bit_index ÷ 32 ))) (PreH15 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH16 : (qn > 0)) (PreH17 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH18 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH19 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH20 : (list_within_bound UINT_MOD l )) (PreH21 : ((last (l) (1)) >= 1)) (PreH22 : (u__mp_size = un)) (PreH23 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH24 : (u__mp_d = qp)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_20 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : ((Znth ((qn - 1 ) - 0 ) l_out 0) = 0)) (PreH2 : (((@Zlength Z) (l_out)) = qn)) (PreH3 : (list_within_bound UINT_MOD l_out )) (PreH4 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH6 : (bit_index_2 <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH12 : (bit_index_2 >= 0)) (PreH13 : (bit_index_2 < 32)) (PreH14 : (un <> 0)) (PreH15 : ((Zabs (un)) <= cap)) (PreH16 : (cap >= 0)) (PreH17 : (cap <= INT_MAX)) (PreH18 : (same_sign z un )) (PreH19 : (adjust = 0)) (PreH20 : (limb_cnt = (bit_index ÷ 32 ))) (PreH21 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH22 : (qn > 0)) (PreH23 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH24 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH25 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH26 : (list_within_bound UINT_MOD l )) (PreH27 : ((last (l) (1)) >= 1)) (PreH28 : (u__mp_size = un)) (PreH29 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH30 : (u__mp_d = qp)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((qn - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (qn - 1 )) ”
.

Definition mpz_div_q_2exp_safety_wit_21 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : ((Znth ((qn - 1 ) - 0 ) l_out 0) <> 0)) (PreH2 : (((@Zlength Z) (l_out)) = qn)) (PreH3 : (list_within_bound UINT_MOD l_out )) (PreH4 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH6 : (bit_index_2 <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH12 : (bit_index_2 >= 0)) (PreH13 : (bit_index_2 < 32)) (PreH14 : (un <> 0)) (PreH15 : ((Zabs (un)) <= cap)) (PreH16 : (cap >= 0)) (PreH17 : (cap <= INT_MAX)) (PreH18 : (same_sign z un )) (PreH19 : (adjust = 0)) (PreH20 : (limb_cnt = (bit_index ÷ 32 ))) (PreH21 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH22 : (qn > 0)) (PreH23 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH24 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH25 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH26 : (list_within_bound UINT_MOD l )) (PreH27 : ((last (l) (1)) >= 1)) (PreH28 : (u__mp_size = un)) (PreH29 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH30 : (u__mp_d = qp)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((qn - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (qn - 0 )) ”
.

Definition mpz_div_q_2exp_safety_wit_22 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = qn)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH5 : (bit_index_2 <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH11 : (bit_index_2 >= 0)) (PreH12 : (bit_index_2 < 32)) (PreH13 : (un <> 0)) (PreH14 : ((Zabs (un)) <= cap)) (PreH15 : (cap >= 0)) (PreH16 : (cap <= INT_MAX)) (PreH17 : (same_sign z un )) (PreH18 : (adjust = 0)) (PreH19 : (limb_cnt = (bit_index ÷ 32 ))) (PreH20 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH21 : (qn > 0)) (PreH22 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH23 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH24 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH25 : (list_within_bound UINT_MOD l )) (PreH26 : ((last (l) (1)) >= 1)) (PreH27 : (u__mp_size = un)) (PreH28 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH29 : (u__mp_d = qp)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((qn - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (qn - 1 )) ”
.

Definition mpz_div_q_2exp_safety_wit_23 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = qn)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH5 : (bit_index_2 <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH11 : (bit_index_2 >= 0)) (PreH12 : (bit_index_2 < 32)) (PreH13 : (un <> 0)) (PreH14 : ((Zabs (un)) <= cap)) (PreH15 : (cap >= 0)) (PreH16 : (cap <= INT_MAX)) (PreH17 : (same_sign z un )) (PreH18 : (adjust = 0)) (PreH19 : (limb_cnt = (bit_index ÷ 32 ))) (PreH20 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH21 : (qn > 0)) (PreH22 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH23 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH24 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH25 : (list_within_bound UINT_MOD l )) (PreH26 : ((last (l) (1)) >= 1)) (PreH27 : (u__mp_size = un)) (PreH28 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH29 : (u__mp_d = qp)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_div_q_2exp_safety_wit_24 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = qn)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH5 : (bit_index_2 <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH11 : (bit_index_2 >= 0)) (PreH12 : (bit_index_2 < 32)) (PreH13 : (un <> 0)) (PreH14 : ((Zabs (un)) <= cap)) (PreH15 : (cap >= 0)) (PreH16 : (cap <= INT_MAX)) (PreH17 : (same_sign z un )) (PreH18 : (adjust = 0)) (PreH19 : (limb_cnt = (bit_index ÷ 32 ))) (PreH20 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH21 : (qn > 0)) (PreH22 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH23 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH24 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH25 : (list_within_bound UINT_MOD l )) (PreH26 : ((last (l) (1)) >= 1)) (PreH27 : (u__mp_size = un)) (PreH28 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH29 : (u__mp_d = qp)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_25 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : ((Znth ((qn - 1 ) - 0 ) l_out 0) <> 0)) (PreH2 : (((@Zlength Z) (l_out)) = qn)) (PreH3 : (list_within_bound UINT_MOD l_out )) (PreH4 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH6 : (bit_index_2 <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH12 : (bit_index_2 >= 0)) (PreH13 : (bit_index_2 < 32)) (PreH14 : (un <> 0)) (PreH15 : ((Zabs (un)) <= cap)) (PreH16 : (cap >= 0)) (PreH17 : (cap <= INT_MAX)) (PreH18 : (same_sign z un )) (PreH19 : (adjust = 0)) (PreH20 : (limb_cnt = (bit_index ÷ 32 ))) (PreH21 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH22 : (qn > 0)) (PreH23 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH24 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH25 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH26 : (list_within_bound UINT_MOD l )) (PreH27 : ((last (l) (1)) >= 1)) (PreH28 : (u__mp_size = un)) (PreH29 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH30 : (u__mp_d = qp)) (PreH31 : (adjust <> 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (qn - 0 ))
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> (qn - 0 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ False ”
.

Definition mpz_div_q_2exp_safety_wit_26 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : ((Znth ((qn - 1 ) - 0 ) l_out 0) = 0)) (PreH2 : (((@Zlength Z) (l_out)) = qn)) (PreH3 : (list_within_bound UINT_MOD l_out )) (PreH4 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH6 : (bit_index_2 <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH12 : (bit_index_2 >= 0)) (PreH13 : (bit_index_2 < 32)) (PreH14 : (un <> 0)) (PreH15 : ((Zabs (un)) <= cap)) (PreH16 : (cap >= 0)) (PreH17 : (cap <= INT_MAX)) (PreH18 : (same_sign z un )) (PreH19 : (adjust = 0)) (PreH20 : (limb_cnt = (bit_index ÷ 32 ))) (PreH21 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH22 : (qn > 0)) (PreH23 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH24 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH25 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH26 : (list_within_bound UINT_MOD l )) (PreH27 : ((last (l) (1)) >= 1)) (PreH28 : (u__mp_size = un)) (PreH29 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH30 : (u__mp_d = qp)) (PreH31 : (adjust <> 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (qn - 1 ))
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> (qn - 1 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ False ”
.

Definition mpz_div_q_2exp_safety_wit_27 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 = 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH7 : (bit_index_2 >= 0)) (PreH8 : (bit_index_2 < 32)) (PreH9 : (un <> 0)) (PreH10 : ((Zabs (un)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z un )) (PreH14 : (adjust = 0)) (PreH15 : (limb_cnt = (bit_index ÷ 32 ))) (PreH16 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH17 : (qn > 0)) (PreH18 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH19 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH20 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH21 : (list_within_bound UINT_MOD l )) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_size = un)) (PreH24 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH25 : (u__mp_d = qp)) (PreH26 : (adjust <> 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> qn)
  **  (UIntArray.seg qp 0 qn ((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)) )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ False ”
.

Definition mpz_div_q_2exp_safety_wit_28 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH2 : (mode <> 1)) (PreH3 : (size > 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> 0)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_29 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH2 : (mode <> 0)) (PreH3 : (size <= 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> 0)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_30 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : ((Znth ((qn - 1 ) - 0 ) l_out 0) <> 0)) (PreH2 : (((@Zlength Z) (l_out)) = qn)) (PreH3 : (list_within_bound UINT_MOD l_out )) (PreH4 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH6 : (bit_index_2 <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH12 : (bit_index_2 >= 0)) (PreH13 : (bit_index_2 < 32)) (PreH14 : (un <> 0)) (PreH15 : ((Zabs (un)) <= cap)) (PreH16 : (cap >= 0)) (PreH17 : (cap <= INT_MAX)) (PreH18 : (same_sign z un )) (PreH19 : (adjust = 0)) (PreH20 : (limb_cnt = (bit_index ÷ 32 ))) (PreH21 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH22 : (qn > 0)) (PreH23 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH24 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH25 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH26 : (list_within_bound UINT_MOD l )) (PreH27 : ((last (l) (1)) >= 1)) (PreH28 : (u__mp_size = un)) (PreH29 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH30 : (u__mp_d = qp)) (PreH31 : (adjust = 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (qn - 0 ))
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> (qn - 0 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_31 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : ((Znth ((qn - 1 ) - 0 ) l_out 0) = 0)) (PreH2 : (((@Zlength Z) (l_out)) = qn)) (PreH3 : (list_within_bound UINT_MOD l_out )) (PreH4 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH6 : (bit_index_2 <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH12 : (bit_index_2 >= 0)) (PreH13 : (bit_index_2 < 32)) (PreH14 : (un <> 0)) (PreH15 : ((Zabs (un)) <= cap)) (PreH16 : (cap >= 0)) (PreH17 : (cap <= INT_MAX)) (PreH18 : (same_sign z un )) (PreH19 : (adjust = 0)) (PreH20 : (limb_cnt = (bit_index ÷ 32 ))) (PreH21 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH22 : (qn > 0)) (PreH23 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH24 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH25 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH26 : (list_within_bound UINT_MOD l )) (PreH27 : ((last (l) (1)) >= 1)) (PreH28 : (u__mp_size = un)) (PreH29 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH30 : (u__mp_d = qp)) (PreH31 : (adjust = 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (qn - 1 ))
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> (qn - 1 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_32 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 = 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH7 : (bit_index_2 >= 0)) (PreH8 : (bit_index_2 < 32)) (PreH9 : (un <> 0)) (PreH10 : ((Zabs (un)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z un )) (PreH14 : (adjust = 0)) (PreH15 : (limb_cnt = (bit_index ÷ 32 ))) (PreH16 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH17 : (qn > 0)) (PreH18 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH19 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH20 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH21 : (list_within_bound UINT_MOD l )) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_size = un)) (PreH24 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH25 : (u__mp_d = qp)) (PreH26 : (adjust = 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> qn)
  **  (UIntArray.seg qp 0 qn ((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)) )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_div_q_2exp_safety_wit_33 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size < 0)) (PreH2 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH3 : (mode <> 1)) (PreH4 : (size > 0)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (size <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : ((Zabs (size)) <= cap)) (PreH12 : (cap >= 0)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (same_sign z size )),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> 0)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ False ”
.

Definition mpz_div_q_2exp_safety_wit_34 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size >= 0)) (PreH2 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH3 : (mode <> 0)) (PreH4 : (size <= 0)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (size <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : ((Zabs (size)) <= cap)) (PreH12 : (cap >= 0)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (same_sign z size )),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> 0)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ False ”
.

Definition mpz_div_q_2exp_entail_wit_1 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z)  (PreH1 : (q = u)) (PreH2 : (mode = 2)) (PreH3 : (bit_index >= 0)) (PreH4 : ((bit_index ÷ 32 ) <= INT_MAX)),
  (store_Z q z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z)  (PreH1 : (q = u)) (PreH2 : (mode = 2)) (PreH3 : (bit_index >= 0)) (PreH4 : ((bit_index ÷ 32 ) <= INT_MAX)),
  (store_Z q z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
).

Definition mpz_div_q_2exp_entail_wit_2_1 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign z size )) (PreH2 : (z__mp_alloc = (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap)))) (PreH3 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0)) (PreH4 : (mode <> 1)) (PreH5 : (size > 0)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (size <> 0)) (PreH8 : (q = u)) (PreH9 : (mode = 2)) (PreH10 : (bit_index >= 0)) (PreH11 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (cap >= 0)) (PreH14 : (cap <= INT_MAX)) (PreH15 : (same_sign z size )),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap)) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (l: (@list Z))  (cap_2: Z)  (u__mp_size: Z)  (u__mp_alloc: Z)  (u__mp_d: Z) ,
  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((bit_index % ( 32 ) ) = (bit_index % ( 32 ) )) ”
  &&  “ ((bit_index % ( 32 ) ) >= 0) ”
  &&  “ ((bit_index % ( 32 ) ) < 32) ”
  &&  “ (size <> 0) ”
  &&  “ ((Zabs (size)) <= cap_2) ”
  &&  “ (cap_2 >= 0) ”
  &&  “ (cap_2 <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  “ (0 = 0) ”
  &&  “ ((signed_last_nbits ((bit_index ÷ 32 )) (32)) = (bit_index ÷ 32 )) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) = ((Zabs (size)) - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0) ”
  &&  “ (((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) = (Zabs (size))) ”
  &&  “ (((@Zlength Z) (l)) = ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_size = size) ”
  &&  “ (u__mp_alloc = (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap_2))) ”
  &&  “ (u__mp_d = retval_2) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.full retval_2 ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) l )
  **  (UIntArray.undef_seg retval_2 ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap_2)) )
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (z__mp_alloc >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign z size )) (PreH6 : (z__mp_alloc = (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap)))) (PreH7 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0)) (PreH8 : (mode <> 1)) (PreH9 : (size > 0)) (PreH10 : (retval = (Zabs (size)))) (PreH11 : (size <> 0)) (PreH12 : (q = u)) (PreH13 : (mode = 2)) (PreH14 : (bit_index >= 0)) (PreH15 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH16 : ((Zabs (size)) <= cap)) (PreH17 : (cap >= 0)) (PreH18 : (cap <= INT_MAX)) (PreH19 : (same_sign z size )),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap)) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (l: (@list Z))  (cap_2: Z) ,
  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((bit_index % ( 32 ) ) >= 0) ”
  &&  “ ((bit_index % ( 32 ) ) < 32) ”
  &&  “ (size <> 0) ”
  &&  “ ((Zabs (size)) <= cap_2) ”
  &&  “ (cap_2 >= 0) ”
  &&  “ (cap_2 <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((signed_last_nbits ((bit_index ÷ 32 )) (32)) = (bit_index ÷ 32 )) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) = ((Zabs (size)) - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0) ”
  &&  “ (((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) = (Zabs (size))) ”
  &&  “ (((@Zlength Z) (l)) = ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap_2)))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.full retval_2 ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) l )
  **  (UIntArray.undef_seg retval_2 ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap_2)) )
).

Definition mpz_div_q_2exp_entail_wit_2_2 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign z size )) (PreH2 : (z__mp_alloc = (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap)))) (PreH3 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0)) (PreH4 : (mode <> 0)) (PreH5 : (size <= 0)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (size <> 0)) (PreH8 : (q = u)) (PreH9 : (mode = 2)) (PreH10 : (bit_index >= 0)) (PreH11 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (cap >= 0)) (PreH14 : (cap <= INT_MAX)) (PreH15 : (same_sign z size )),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap)) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (l: (@list Z))  (cap_2: Z)  (u__mp_size: Z)  (u__mp_alloc: Z)  (u__mp_d: Z) ,
  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((bit_index % ( 32 ) ) = (bit_index % ( 32 ) )) ”
  &&  “ ((bit_index % ( 32 ) ) >= 0) ”
  &&  “ ((bit_index % ( 32 ) ) < 32) ”
  &&  “ (size <> 0) ”
  &&  “ ((Zabs (size)) <= cap_2) ”
  &&  “ (cap_2 >= 0) ”
  &&  “ (cap_2 <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  “ (0 = 0) ”
  &&  “ ((signed_last_nbits ((bit_index ÷ 32 )) (32)) = (bit_index ÷ 32 )) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) = ((Zabs (size)) - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0) ”
  &&  “ (((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) = (Zabs (size))) ”
  &&  “ (((@Zlength Z) (l)) = ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_size = size) ”
  &&  “ (u__mp_alloc = (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap_2))) ”
  &&  “ (u__mp_d = retval_2) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.full retval_2 ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) l )
  **  (UIntArray.undef_seg retval_2 ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap_2)) )
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (size: Z) (cap: Z) (retval: Z) (retval_2: Z) (z__mp_alloc: Z)  (PreH1 : (z__mp_alloc <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (z__mp_alloc >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign z size )) (PreH6 : (z__mp_alloc = (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap)))) (PreH7 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0)) (PreH8 : (mode <> 0)) (PreH9 : (size <= 0)) (PreH10 : (retval = (Zabs (size)))) (PreH11 : (size <> 0)) (PreH12 : (q = u)) (PreH13 : (mode = 2)) (PreH14 : (bit_index >= 0)) (PreH15 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH16 : ((Zabs (size)) <= cap)) (PreH17 : (cap >= 0)) (PreH18 : (cap <= INT_MAX)) (PreH19 : (same_sign z size )),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (size)) (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap)) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (l: (@list Z))  (cap_2: Z) ,
  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((bit_index % ( 32 ) ) >= 0) ”
  &&  “ ((bit_index % ( 32 ) ) < 32) ”
  &&  “ (size <> 0) ”
  &&  “ ((Zabs (size)) <= cap_2) ”
  &&  “ (cap_2 >= 0) ”
  &&  “ (cap_2 <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((signed_last_nbits ((bit_index ÷ 32 )) (32)) = (bit_index ÷ 32 )) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) = ((Zabs (size)) - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0) ”
  &&  “ (((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) = (Zabs (size))) ”
  &&  “ (((@Zlength Z) (l)) = ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap_2)))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.full retval_2 ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) l )
  **  (UIntArray.undef_seg retval_2 ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) + (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) (Z.max ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) )) (cap_2)) )
).

Definition mpz_div_q_2exp_entail_wit_3_1 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size < 0)) (PreH2 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH3 : (mode <> 0)) (PreH4 : (size <= 0)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (size <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : ((Zabs (size)) <= cap)) (PreH12 : (cap >= 0)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (same_sign z size )),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "qn" ) )) # Int  |-> 0)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (q = u) ”
  &&  “ (bit_index >= 0) ”
  &&  “ (size < 0) ”
  &&  “ (same_sign z size ) ”
  &&  (store_Z q (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) )
  **  ((( &( "bit_index" ) )) # UInt64  |->_)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (cap >= INT_MIN)) (PreH2 : (size < 0)) (PreH3 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH4 : (mode <> 0)) (PreH5 : (size <= 0)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (size <> 0)) (PreH8 : (q = u)) (PreH9 : (mode = 2)) (PreH10 : (bit_index >= 0)) (PreH11 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (cap >= 0)) (PreH14 : (cap <= INT_MAX)) (PreH15 : (same_sign z size )),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  EX (ptr_2: Z)  (cap_2: Z) ,
  “ (same_sign (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) 0 ) ”
  &&  “ ((Zabs (0)) <= cap_2) ”
  &&  “ (q = u) ”
  &&  “ (bit_index >= 0) ”
  &&  “ (size < 0) ”
  &&  “ (same_sign z size ) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs (0)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))))) (Zabs (0)) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_div_q_2exp_entail_wit_3_2 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (un < 0)) (PreH2 : ((Znth ((qn - 1 ) - 0 ) l_out 0) <> 0)) (PreH3 : (((@Zlength Z) (l_out)) = qn)) (PreH4 : (list_within_bound UINT_MOD l_out )) (PreH5 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH7 : (bit_index_2 <> 0)) (PreH8 : (q = u)) (PreH9 : (mode = 2)) (PreH10 : (bit_index >= 0)) (PreH11 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH12 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH13 : (bit_index_2 >= 0)) (PreH14 : (bit_index_2 < 32)) (PreH15 : (un <> 0)) (PreH16 : ((Zabs (un)) <= cap)) (PreH17 : (cap >= 0)) (PreH18 : (cap <= INT_MAX)) (PreH19 : (same_sign z un )) (PreH20 : (adjust = 0)) (PreH21 : (limb_cnt = (bit_index ÷ 32 ))) (PreH22 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH23 : (qn > 0)) (PreH24 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH25 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH26 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH27 : (list_within_bound UINT_MOD l )) (PreH28 : ((last (l) (1)) >= 1)) (PreH29 : (u__mp_size = un)) (PreH30 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH31 : (u__mp_d = qp)) (PreH32 : (adjust = 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (qn - 0 ))
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> (qn - 0 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (q = u) ”
  &&  “ (bit_index >= 0) ”
  &&  “ (un < 0) ”
  &&  “ (same_sign z un ) ”
  &&  (store_Z q (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) )
  **  ((( &( "bit_index" ) )) # UInt64  |->_)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |->_)
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (u__mp_alloc <= INT_MAX)) (PreH2 : (u__mp_alloc >= INT_MIN)) (PreH3 : (un < 0)) (PreH4 : ((Znth ((qn - 1 ) - 0 ) l_out 0) <> 0)) (PreH5 : (((@Zlength Z) (l_out)) = qn)) (PreH6 : (list_within_bound UINT_MOD l_out )) (PreH7 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH9 : (bit_index_2 <> 0)) (PreH10 : (q = u)) (PreH11 : (mode = 2)) (PreH12 : (bit_index >= 0)) (PreH13 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH14 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH15 : (bit_index_2 >= 0)) (PreH16 : (bit_index_2 < 32)) (PreH17 : (un <> 0)) (PreH18 : ((Zabs (un)) <= cap)) (PreH19 : (cap >= 0)) (PreH20 : (cap <= INT_MAX)) (PreH21 : (same_sign z un )) (PreH22 : (adjust = 0)) (PreH23 : (limb_cnt = (bit_index ÷ 32 ))) (PreH24 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH25 : (qn > 0)) (PreH26 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH27 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH28 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH29 : (list_within_bound UINT_MOD l )) (PreH30 : ((last (l) (1)) >= 1)) (PreH31 : (u__mp_size = un)) (PreH32 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH33 : (u__mp_d = qp)) (PreH34 : (adjust = 0)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) (qn - 0 ) ) ”
  &&  “ ((Zabs ((qn - 0 ))) <= cap_2) ”
  &&  “ (q = u) ”
  &&  “ (bit_index >= 0) ”
  &&  “ (un < 0) ”
  &&  “ (same_sign z un ) ”
  &&  (UIntArray.undef_seg ptr (Zabs ((qn - 0 ))) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))))) (Zabs ((qn - 0 ))) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_div_q_2exp_entail_wit_3_3 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (un < 0)) (PreH2 : ((Znth ((qn - 1 ) - 0 ) l_out 0) = 0)) (PreH3 : (((@Zlength Z) (l_out)) = qn)) (PreH4 : (list_within_bound UINT_MOD l_out )) (PreH5 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH7 : (bit_index_2 <> 0)) (PreH8 : (q = u)) (PreH9 : (mode = 2)) (PreH10 : (bit_index >= 0)) (PreH11 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH12 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH13 : (bit_index_2 >= 0)) (PreH14 : (bit_index_2 < 32)) (PreH15 : (un <> 0)) (PreH16 : ((Zabs (un)) <= cap)) (PreH17 : (cap >= 0)) (PreH18 : (cap <= INT_MAX)) (PreH19 : (same_sign z un )) (PreH20 : (adjust = 0)) (PreH21 : (limb_cnt = (bit_index ÷ 32 ))) (PreH22 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH23 : (qn > 0)) (PreH24 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH25 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH26 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH27 : (list_within_bound UINT_MOD l )) (PreH28 : ((last (l) (1)) >= 1)) (PreH29 : (u__mp_size = un)) (PreH30 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH31 : (u__mp_d = qp)) (PreH32 : (adjust = 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (qn - 1 ))
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> (qn - 1 ))
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (q = u) ”
  &&  “ (bit_index >= 0) ”
  &&  “ (un < 0) ”
  &&  “ (same_sign z un ) ”
  &&  (store_Z q (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) )
  **  ((( &( "bit_index" ) )) # UInt64  |->_)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |->_)
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (u__mp_alloc <= INT_MAX)) (PreH2 : (u__mp_alloc >= INT_MIN)) (PreH3 : (un < 0)) (PreH4 : ((Znth ((qn - 1 ) - 0 ) l_out 0) = 0)) (PreH5 : (((@Zlength Z) (l_out)) = qn)) (PreH6 : (list_within_bound UINT_MOD l_out )) (PreH7 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH9 : (bit_index_2 <> 0)) (PreH10 : (q = u)) (PreH11 : (mode = 2)) (PreH12 : (bit_index >= 0)) (PreH13 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH14 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH15 : (bit_index_2 >= 0)) (PreH16 : (bit_index_2 < 32)) (PreH17 : (un <> 0)) (PreH18 : ((Zabs (un)) <= cap)) (PreH19 : (cap >= 0)) (PreH20 : (cap <= INT_MAX)) (PreH21 : (same_sign z un )) (PreH22 : (adjust = 0)) (PreH23 : (limb_cnt = (bit_index ÷ 32 ))) (PreH24 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH25 : (qn > 0)) (PreH26 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH27 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH28 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH29 : (list_within_bound UINT_MOD l )) (PreH30 : ((last (l) (1)) >= 1)) (PreH31 : (u__mp_size = un)) (PreH32 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH33 : (u__mp_d = qp)) (PreH34 : (adjust = 0)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) (qn - 1 ) ) ”
  &&  “ ((Zabs ((qn - 1 ))) <= cap_2) ”
  &&  “ (q = u) ”
  &&  “ (bit_index >= 0) ”
  &&  “ (un < 0) ”
  &&  “ (same_sign z un ) ”
  &&  (UIntArray.undef_seg ptr (Zabs ((qn - 1 ))) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))))) (Zabs ((qn - 1 ))) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_div_q_2exp_entail_wit_3_4 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (un < 0)) (PreH2 : (bit_index_2 = 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH8 : (bit_index_2 >= 0)) (PreH9 : (bit_index_2 < 32)) (PreH10 : (un <> 0)) (PreH11 : ((Zabs (un)) <= cap)) (PreH12 : (cap >= 0)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (same_sign z un )) (PreH15 : (adjust = 0)) (PreH16 : (limb_cnt = (bit_index ÷ 32 ))) (PreH17 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH18 : (qn > 0)) (PreH19 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH20 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH21 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH22 : (list_within_bound UINT_MOD l )) (PreH23 : ((last (l) (1)) >= 1)) (PreH24 : (u__mp_size = un)) (PreH25 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH26 : (u__mp_d = qp)) (PreH27 : (adjust = 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> qn)
  **  (UIntArray.seg qp 0 qn ((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)) )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (q = u) ”
  &&  “ (bit_index >= 0) ”
  &&  “ (un < 0) ”
  &&  “ (same_sign z un ) ”
  &&  (store_Z q (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) )
  **  ((( &( "bit_index" ) )) # UInt64  |->_)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |->_)
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (u__mp_alloc <= INT_MAX)) (PreH2 : (u__mp_alloc >= INT_MIN)) (PreH3 : (un < 0)) (PreH4 : (bit_index_2 = 0)) (PreH5 : (q = u)) (PreH6 : (mode = 2)) (PreH7 : (bit_index >= 0)) (PreH8 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH9 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH10 : (bit_index_2 >= 0)) (PreH11 : (bit_index_2 < 32)) (PreH12 : (un <> 0)) (PreH13 : ((Zabs (un)) <= cap)) (PreH14 : (cap >= 0)) (PreH15 : (cap <= INT_MAX)) (PreH16 : (same_sign z un )) (PreH17 : (adjust = 0)) (PreH18 : (limb_cnt = (bit_index ÷ 32 ))) (PreH19 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH20 : (qn > 0)) (PreH21 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH22 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH23 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH24 : (list_within_bound UINT_MOD l )) (PreH25 : ((last (l) (1)) >= 1)) (PreH26 : (u__mp_size = un)) (PreH27 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH28 : (u__mp_d = qp)) (PreH29 : (adjust = 0)),
  (UIntArray.seg qp 0 qn ((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)) )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) qn ) ”
  &&  “ ((Zabs (qn)) <= cap_2) ”
  &&  “ (q = u) ”
  &&  “ (bit_index >= 0) ”
  &&  “ (un < 0) ”
  &&  “ (same_sign z un ) ”
  &&  (UIntArray.undef_seg ptr (Zabs (qn)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))))) (Zabs (qn)) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_div_q_2exp_return_wit_1 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (cap >= 0)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (same_sign z size )),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (q = u) ”
  &&  (store_Z q (Z.quot (z) ((Z.pow (2) (bit_index)))) )
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap >= INT_MIN)) (PreH2 : (size = 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : ((Zabs (size)) <= cap)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : (same_sign z size )),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  EX (ptr_2: Z)  (cap_2: Z) ,
  “ (same_sign (Z.quot (z) ((Z.pow (2) (bit_index)))) 0 ) ”
  &&  “ ((Zabs (0)) <= cap_2) ”
  &&  “ (q = u) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs (0)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Z.quot (z) ((Z.pow (2) (bit_index)))))) (Zabs (0)) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_div_q_2exp_return_wit_2 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (un: Z)  (PreH1 : (q = q)) (PreH2 : (q = u)) (PreH3 : (bit_index >= 0)) (PreH4 : (un < 0)) (PreH5 : (same_sign z un )),
  (store_Z q (-(Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index))))) )
|--
  “ (q = u) ”
  &&  (store_Z q (Z.quot (z) ((Z.pow (2) (bit_index)))) )
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (un: Z)  (PreH1 : (q = u)) (PreH2 : (bit_index >= 0)) (PreH3 : (un < 0)) (PreH4 : (same_sign z un )),
  (store_Z q (-(Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index))))) )
|--
  (store_Z q (Z.quot (z) ((Z.pow (2) (bit_index)))) )
).

Definition mpz_div_q_2exp_return_wit_2_split_goal_spatial :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (un: Z)  (PreH1 : (q = u)) (PreH2 : (bit_index >= 0)) (PreH3 : (un < 0)) (PreH4 : (same_sign z un )),
  (store_Z q (-(Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index))))) )
|--
  (store_Z q (Z.quot (z) ((Z.pow (2) (bit_index)))) )
.

Definition mpz_div_q_2exp_return_wit_3 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size >= 0)) (PreH2 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH3 : (mode <> 1)) (PreH4 : (size > 0)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (size <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : ((Zabs (size)) <= cap)) (PreH12 : (cap >= 0)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (same_sign z size )),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (q = u) ”
  &&  (store_Z q (Z.quot (z) ((Z.pow (2) (bit_index)))) )
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (cap >= INT_MIN)) (PreH2 : (size >= 0)) (PreH3 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH4 : (mode <> 1)) (PreH5 : (size > 0)) (PreH6 : (retval = (Zabs (size)))) (PreH7 : (size <> 0)) (PreH8 : (q = u)) (PreH9 : (mode = 2)) (PreH10 : (bit_index >= 0)) (PreH11 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH12 : ((Zabs (size)) <= cap)) (PreH13 : (cap >= 0)) (PreH14 : (cap <= INT_MAX)) (PreH15 : (same_sign z size )),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  EX (ptr_2: Z)  (cap_2: Z) ,
  “ (same_sign (Z.quot (z) ((Z.pow (2) (bit_index)))) 0 ) ”
  &&  “ ((Zabs (0)) <= cap_2) ”
  &&  “ (q = u) ”
  &&  (UIntArray.undef_seg ptr_2 (Zabs (0)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs ((Z.quot (z) ((Z.pow (2) (bit_index)))))) (Zabs (0)) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_div_q_2exp_return_wit_4 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (un >= 0)) (PreH2 : ((Znth ((qn - 1 ) - 0 ) l_out 0) <> 0)) (PreH3 : (((@Zlength Z) (l_out)) = qn)) (PreH4 : (list_within_bound UINT_MOD l_out )) (PreH5 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH7 : (bit_index_2 <> 0)) (PreH8 : (q = u)) (PreH9 : (mode = 2)) (PreH10 : (bit_index >= 0)) (PreH11 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH12 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH13 : (bit_index_2 >= 0)) (PreH14 : (bit_index_2 < 32)) (PreH15 : (un <> 0)) (PreH16 : ((Zabs (un)) <= cap)) (PreH17 : (cap >= 0)) (PreH18 : (cap <= INT_MAX)) (PreH19 : (same_sign z un )) (PreH20 : (adjust = 0)) (PreH21 : (limb_cnt = (bit_index ÷ 32 ))) (PreH22 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH23 : (qn > 0)) (PreH24 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH25 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH26 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH27 : (list_within_bound UINT_MOD l )) (PreH28 : ((last (l) (1)) >= 1)) (PreH29 : (u__mp_size = un)) (PreH30 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH31 : (u__mp_d = qp)) (PreH32 : (adjust = 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (qn - 0 ))
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (q = u) ”
  &&  (store_Z q (Z.quot (z) ((Z.pow (2) (bit_index)))) )
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (u__mp_alloc <= INT_MAX)) (PreH2 : (u__mp_alloc >= INT_MIN)) (PreH3 : (un >= 0)) (PreH4 : ((Znth ((qn - 1 ) - 0 ) l_out 0) <> 0)) (PreH5 : (((@Zlength Z) (l_out)) = qn)) (PreH6 : (list_within_bound UINT_MOD l_out )) (PreH7 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH9 : (bit_index_2 <> 0)) (PreH10 : (q = u)) (PreH11 : (mode = 2)) (PreH12 : (bit_index >= 0)) (PreH13 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH14 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH15 : (bit_index_2 >= 0)) (PreH16 : (bit_index_2 < 32)) (PreH17 : (un <> 0)) (PreH18 : ((Zabs (un)) <= cap)) (PreH19 : (cap >= 0)) (PreH20 : (cap <= INT_MAX)) (PreH21 : (same_sign z un )) (PreH22 : (adjust = 0)) (PreH23 : (limb_cnt = (bit_index ÷ 32 ))) (PreH24 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH25 : (qn > 0)) (PreH26 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH27 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH28 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH29 : (list_within_bound UINT_MOD l )) (PreH30 : ((last (l) (1)) >= 1)) (PreH31 : (u__mp_size = un)) (PreH32 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH33 : (u__mp_d = qp)) (PreH34 : (adjust = 0)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (Z.quot (z) ((Z.pow (2) (bit_index)))) (qn - 0 ) ) ”
  &&  “ ((Zabs ((qn - 0 ))) <= cap_2) ”
  &&  “ (q = u) ”
  &&  (UIntArray.undef_seg ptr (Zabs ((qn - 0 ))) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Z.quot (z) ((Z.pow (2) (bit_index)))))) (Zabs ((qn - 0 ))) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_div_q_2exp_return_wit_5 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (un >= 0)) (PreH2 : ((Znth ((qn - 1 ) - 0 ) l_out 0) = 0)) (PreH3 : (((@Zlength Z) (l_out)) = qn)) (PreH4 : (list_within_bound UINT_MOD l_out )) (PreH5 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH6 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH7 : (bit_index_2 <> 0)) (PreH8 : (q = u)) (PreH9 : (mode = 2)) (PreH10 : (bit_index >= 0)) (PreH11 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH12 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH13 : (bit_index_2 >= 0)) (PreH14 : (bit_index_2 < 32)) (PreH15 : (un <> 0)) (PreH16 : ((Zabs (un)) <= cap)) (PreH17 : (cap >= 0)) (PreH18 : (cap <= INT_MAX)) (PreH19 : (same_sign z un )) (PreH20 : (adjust = 0)) (PreH21 : (limb_cnt = (bit_index ÷ 32 ))) (PreH22 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH23 : (qn > 0)) (PreH24 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH25 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH26 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH27 : (list_within_bound UINT_MOD l )) (PreH28 : ((last (l) (1)) >= 1)) (PreH29 : (u__mp_size = un)) (PreH30 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH31 : (u__mp_d = qp)) (PreH32 : (adjust = 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> (qn - 1 ))
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (q = u) ”
  &&  (store_Z q (Z.quot (z) ((Z.pow (2) (bit_index)))) )
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (u__mp_alloc <= INT_MAX)) (PreH2 : (u__mp_alloc >= INT_MIN)) (PreH3 : (un >= 0)) (PreH4 : ((Znth ((qn - 1 ) - 0 ) l_out 0) = 0)) (PreH5 : (((@Zlength Z) (l_out)) = qn)) (PreH6 : (list_within_bound UINT_MOD l_out )) (PreH7 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH8 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH9 : (bit_index_2 <> 0)) (PreH10 : (q = u)) (PreH11 : (mode = 2)) (PreH12 : (bit_index >= 0)) (PreH13 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH14 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH15 : (bit_index_2 >= 0)) (PreH16 : (bit_index_2 < 32)) (PreH17 : (un <> 0)) (PreH18 : ((Zabs (un)) <= cap)) (PreH19 : (cap >= 0)) (PreH20 : (cap <= INT_MAX)) (PreH21 : (same_sign z un )) (PreH22 : (adjust = 0)) (PreH23 : (limb_cnt = (bit_index ÷ 32 ))) (PreH24 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH25 : (qn > 0)) (PreH26 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH27 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH28 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH29 : (list_within_bound UINT_MOD l )) (PreH30 : ((last (l) (1)) >= 1)) (PreH31 : (u__mp_size = un)) (PreH32 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH33 : (u__mp_d = qp)) (PreH34 : (adjust = 0)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (Z.quot (z) ((Z.pow (2) (bit_index)))) (qn - 1 ) ) ”
  &&  “ ((Zabs ((qn - 1 ))) <= cap_2) ”
  &&  “ (q = u) ”
  &&  (UIntArray.undef_seg ptr (Zabs ((qn - 1 ))) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Z.quot (z) ((Z.pow (2) (bit_index)))))) (Zabs ((qn - 1 ))) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_div_q_2exp_return_wit_6 :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (un >= 0)) (PreH2 : (bit_index_2 = 0)) (PreH3 : (q = u)) (PreH4 : (mode = 2)) (PreH5 : (bit_index >= 0)) (PreH6 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH7 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH8 : (bit_index_2 >= 0)) (PreH9 : (bit_index_2 < 32)) (PreH10 : (un <> 0)) (PreH11 : ((Zabs (un)) <= cap)) (PreH12 : (cap >= 0)) (PreH13 : (cap <= INT_MAX)) (PreH14 : (same_sign z un )) (PreH15 : (adjust = 0)) (PreH16 : (limb_cnt = (bit_index ÷ 32 ))) (PreH17 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH18 : (qn > 0)) (PreH19 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH20 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH21 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH22 : (list_within_bound UINT_MOD l )) (PreH23 : ((last (l) (1)) >= 1)) (PreH24 : (u__mp_size = un)) (PreH25 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH26 : (u__mp_d = qp)) (PreH27 : (adjust = 0)),
  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> qn)
  **  (UIntArray.seg qp 0 qn ((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)) )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (q = u) ”
  &&  (store_Z q (Z.quot (z) ((Z.pow (2) (bit_index)))) )
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (u__mp_alloc <= INT_MAX)) (PreH2 : (u__mp_alloc >= INT_MIN)) (PreH3 : (un >= 0)) (PreH4 : (bit_index_2 = 0)) (PreH5 : (q = u)) (PreH6 : (mode = 2)) (PreH7 : (bit_index >= 0)) (PreH8 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH9 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH10 : (bit_index_2 >= 0)) (PreH11 : (bit_index_2 < 32)) (PreH12 : (un <> 0)) (PreH13 : ((Zabs (un)) <= cap)) (PreH14 : (cap >= 0)) (PreH15 : (cap <= INT_MAX)) (PreH16 : (same_sign z un )) (PreH17 : (adjust = 0)) (PreH18 : (limb_cnt = (bit_index ÷ 32 ))) (PreH19 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH20 : (qn > 0)) (PreH21 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH22 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH23 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH24 : (list_within_bound UINT_MOD l )) (PreH25 : ((last (l) (1)) >= 1)) (PreH26 : (u__mp_size = un)) (PreH27 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH28 : (u__mp_d = qp)) (PreH29 : (adjust = 0)),
  (UIntArray.seg qp 0 qn ((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)) )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  EX (ptr: Z)  (cap_2: Z) ,
  “ (same_sign (Z.quot (z) ((Z.pow (2) (bit_index)))) qn ) ”
  &&  “ ((Zabs (qn)) <= cap_2) ”
  &&  “ (q = u) ”
  &&  (UIntArray.undef_seg ptr (Zabs (qn)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs ((Z.quot (z) ((Z.pow (2) (bit_index)))))) (Zabs (qn)) )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap_2)
).

Definition mpz_div_q_2exp_partial_solve_wit_1 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size = 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (cap >= 0)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (same_sign z size )),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (size = 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
.

Definition mpz_div_q_2exp_partial_solve_wit_2_pure :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (cap >= 0)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (bit_index <= UINT64_MAX)) (PreH2 : ((signed_last_nbits ((bit_index ÷ 32 )) (32)) <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (mode <= INT_MAX)) (PreH5 : (cap >= INT_MIN)) (PreH6 : ((signed_last_nbits ((bit_index ÷ 32 )) (32)) >= INT_MIN)) (PreH7 : (size >= INT_MIN)) (PreH8 : (mode >= INT_MIN)) (PreH9 : (size <> 0)) (PreH10 : (q = u)) (PreH11 : (mode = 2)) (PreH12 : (bit_index >= 0)) (PreH13 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH14 : ((Zabs (size)) <= cap)) (PreH15 : (cap >= 0)) (PreH16 : (cap <= INT_MAX)) (PreH17 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (INT_MIN < size) ”
).

Definition mpz_div_q_2exp_partial_solve_wit_2_pure_split_goal_1 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (bit_index <= UINT64_MAX)) (PreH2 : ((signed_last_nbits ((bit_index ÷ 32 )) (32)) <= INT_MAX)) (PreH3 : (size <= INT_MAX)) (PreH4 : (mode <= INT_MAX)) (PreH5 : (cap >= INT_MIN)) (PreH6 : ((signed_last_nbits ((bit_index ÷ 32 )) (32)) >= INT_MIN)) (PreH7 : (size >= INT_MIN)) (PreH8 : (mode >= INT_MIN)) (PreH9 : (size <> 0)) (PreH10 : (q = u)) (PreH11 : (mode = 2)) (PreH12 : (bit_index >= 0)) (PreH13 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH14 : ((Zabs (size)) <= cap)) (PreH15 : (cap >= 0)) (PreH16 : (cap <= INT_MAX)) (PreH17 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index)
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |->_)
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (INT_MIN < size) ”
.

Definition mpz_div_q_2exp_partial_solve_wit_2_aux :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (size <> 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (cap >= 0)) (PreH8 : (cap <= INT_MAX)) (PreH9 : (same_sign z size )),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (INT_MIN < size) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (size <> 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
.

Definition mpz_div_q_2exp_partial_solve_wit_2 := mpz_div_q_2exp_partial_solve_wit_2_pure -> mpz_div_q_2exp_partial_solve_wit_2_aux.

Definition mpz_div_q_2exp_partial_solve_wit_3_pure :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0)) (PreH2 : (mode <> 1)) (PreH3 : (size > 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= INT_MAX) ”
.

Definition mpz_div_q_2exp_partial_solve_wit_3_aux :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0)) (PreH2 : (mode <> 1)) (PreH3 : (size > 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) >= 0) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0) ”
  &&  “ (mode <> 1) ”
  &&  “ (size > 0) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (size <> 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_div_q_2exp_partial_solve_wit_3 := mpz_div_q_2exp_partial_solve_wit_3_pure -> mpz_div_q_2exp_partial_solve_wit_3_aux.

Definition mpz_div_q_2exp_partial_solve_wit_4_pure :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0)) (PreH2 : (mode <> 0)) (PreH3 : (size <= 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> (bit_index % ( 32 ) ))
  **  ((( &( "un" ) )) # Int  |-> size)
  **  ((( &( "qn" ) )) # Int  |-> (retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ))
  **  ((( &( "limb_cnt" ) )) # Int  |-> (signed_last_nbits ((bit_index ÷ 32 )) (32)))
  **  ((( &( "qp" ) )) # Ptr  |->_)
  **  ((( &( "adjust" ) )) # Int  |-> 0)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= INT_MAX) ”
.

Definition mpz_div_q_2exp_partial_solve_wit_4_aux :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0)) (PreH2 : (mode <> 0)) (PreH3 : (size <= 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) >= 0) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) > 0) ”
  &&  “ (mode <> 0) ”
  &&  “ (size <= 0) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (size <> 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_div_q_2exp_partial_solve_wit_4 := mpz_div_q_2exp_partial_solve_wit_4_pure -> mpz_div_q_2exp_partial_solve_wit_4_aux.

Definition mpz_div_q_2exp_partial_solve_wit_5_pure :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 <> 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH7 : (bit_index_2 >= 0)) (PreH8 : (bit_index_2 < 32)) (PreH9 : (un <> 0)) (PreH10 : ((Zabs (un)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z un )) (PreH14 : (adjust = 0)) (PreH15 : (limb_cnt = (bit_index ÷ 32 ))) (PreH16 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH17 : (qn > 0)) (PreH18 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH19 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH20 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH21 : (list_within_bound UINT_MOD l )) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_size = un)) (PreH24 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH25 : (u__mp_d = qp)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (1 <= (bit_index % ( 32 ) )) ”
  &&  “ ((bit_index ÷ 32 ) >= 0) ”
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 <= UINT64_MAX)) (PreH2 : (u__mp_alloc <= INT_MAX)) (PreH3 : (u__mp_size <= INT_MAX)) (PreH4 : (qn <= INT_MAX)) (PreH5 : (limb_cnt <= INT_MAX)) (PreH6 : (adjust <= INT_MAX)) (PreH7 : (un <= INT_MAX)) (PreH8 : (mode <= INT_MAX)) (PreH9 : (u__mp_alloc >= INT_MIN)) (PreH10 : (u__mp_size >= INT_MIN)) (PreH11 : (qn >= INT_MIN)) (PreH12 : (limb_cnt >= INT_MIN)) (PreH13 : (adjust >= INT_MIN)) (PreH14 : (un >= INT_MIN)) (PreH15 : (mode >= INT_MIN)) (PreH16 : (bit_index_2 <> 0)) (PreH17 : (q = u)) (PreH18 : (mode = 2)) (PreH19 : (bit_index >= 0)) (PreH20 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH21 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH22 : (bit_index_2 >= 0)) (PreH23 : (bit_index_2 < 32)) (PreH24 : (un <> 0)) (PreH25 : ((Zabs (un)) <= cap)) (PreH26 : (cap >= 0)) (PreH27 : (cap <= INT_MAX)) (PreH28 : (same_sign z un )) (PreH29 : (adjust = 0)) (PreH30 : (limb_cnt = (bit_index ÷ 32 ))) (PreH31 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH32 : (qn > 0)) (PreH33 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH34 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH35 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH36 : (list_within_bound UINT_MOD l )) (PreH37 : ((last (l) (1)) >= 1)) (PreH38 : (u__mp_size = un)) (PreH39 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH40 : (u__mp_d = qp)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((bit_index ÷ 32 ) >= 0) ”
  &&  “ (1 <= (bit_index % ( 32 ) )) ”
).

Definition mpz_div_q_2exp_partial_solve_wit_5_pure_split_goal_1 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 <= UINT64_MAX)) (PreH2 : (u__mp_alloc <= INT_MAX)) (PreH3 : (u__mp_size <= INT_MAX)) (PreH4 : (qn <= INT_MAX)) (PreH5 : (limb_cnt <= INT_MAX)) (PreH6 : (adjust <= INT_MAX)) (PreH7 : (un <= INT_MAX)) (PreH8 : (mode <= INT_MAX)) (PreH9 : (u__mp_alloc >= INT_MIN)) (PreH10 : (u__mp_size >= INT_MIN)) (PreH11 : (qn >= INT_MIN)) (PreH12 : (limb_cnt >= INT_MIN)) (PreH13 : (adjust >= INT_MIN)) (PreH14 : (un >= INT_MIN)) (PreH15 : (mode >= INT_MIN)) (PreH16 : (bit_index_2 <> 0)) (PreH17 : (q = u)) (PreH18 : (mode = 2)) (PreH19 : (bit_index >= 0)) (PreH20 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH21 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH22 : (bit_index_2 >= 0)) (PreH23 : (bit_index_2 < 32)) (PreH24 : (un <> 0)) (PreH25 : ((Zabs (un)) <= cap)) (PreH26 : (cap >= 0)) (PreH27 : (cap <= INT_MAX)) (PreH28 : (same_sign z un )) (PreH29 : (adjust = 0)) (PreH30 : (limb_cnt = (bit_index ÷ 32 ))) (PreH31 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH32 : (qn > 0)) (PreH33 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH34 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH35 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH36 : (list_within_bound UINT_MOD l )) (PreH37 : ((last (l) (1)) >= 1)) (PreH38 : (u__mp_size = un)) (PreH39 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH40 : (u__mp_d = qp)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((bit_index ÷ 32 ) >= 0) ”
.

Definition mpz_div_q_2exp_partial_solve_wit_5_pure_split_goal_2 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 <= UINT64_MAX)) (PreH2 : (u__mp_alloc <= INT_MAX)) (PreH3 : (u__mp_size <= INT_MAX)) (PreH4 : (qn <= INT_MAX)) (PreH5 : (limb_cnt <= INT_MAX)) (PreH6 : (adjust <= INT_MAX)) (PreH7 : (un <= INT_MAX)) (PreH8 : (mode <= INT_MAX)) (PreH9 : (u__mp_alloc >= INT_MIN)) (PreH10 : (u__mp_size >= INT_MIN)) (PreH11 : (qn >= INT_MIN)) (PreH12 : (limb_cnt >= INT_MIN)) (PreH13 : (adjust >= INT_MIN)) (PreH14 : (un >= INT_MIN)) (PreH15 : (mode >= INT_MIN)) (PreH16 : (bit_index_2 <> 0)) (PreH17 : (q = u)) (PreH18 : (mode = 2)) (PreH19 : (bit_index >= 0)) (PreH20 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH21 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH22 : (bit_index_2 >= 0)) (PreH23 : (bit_index_2 < 32)) (PreH24 : (un <> 0)) (PreH25 : ((Zabs (un)) <= cap)) (PreH26 : (cap >= 0)) (PreH27 : (cap <= INT_MAX)) (PreH28 : (same_sign z un )) (PreH29 : (adjust = 0)) (PreH30 : (limb_cnt = (bit_index ÷ 32 ))) (PreH31 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH32 : (qn > 0)) (PreH33 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH34 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH35 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH36 : (list_within_bound UINT_MOD l )) (PreH37 : ((last (l) (1)) >= 1)) (PreH38 : (u__mp_size = un)) (PreH39 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH40 : (u__mp_d = qp)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (1 <= (bit_index % ( 32 ) )) ”
.

Definition mpz_div_q_2exp_partial_solve_wit_5_aux :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 <> 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH7 : (bit_index_2 >= 0)) (PreH8 : (bit_index_2 < 32)) (PreH9 : (un <> 0)) (PreH10 : ((Zabs (un)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z un )) (PreH14 : (adjust = 0)) (PreH15 : (limb_cnt = (bit_index ÷ 32 ))) (PreH16 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH17 : (qn > 0)) (PreH18 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH19 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH20 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH21 : (list_within_bound UINT_MOD l )) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_size = un)) (PreH24 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH25 : (u__mp_d = qp)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (qn > 0) ”
  &&  “ ((qn + limb_cnt ) <= INT_MAX) ”
  &&  “ (limb_cnt >= 0) ”
  &&  “ (1 <= bit_index_2) ”
  &&  “ (bit_index_2 < 32) ”
  &&  “ ((u__mp_d + (limb_cnt * sizeof(UINT))) = (qp + (limb_cnt * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (qn + limb_cnt )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (bit_index_2 <> 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ (bit_index_2 = (bit_index % ( 32 ) )) ”
  &&  “ (bit_index_2 >= 0) ”
  &&  “ (bit_index_2 < 32) ”
  &&  “ (un <> 0) ”
  &&  “ ((Zabs (un)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z un ) ”
  &&  “ (adjust = 0) ”
  &&  “ (limb_cnt = (bit_index ÷ 32 )) ”
  &&  “ (qn = ((Zabs (un)) - limb_cnt )) ”
  &&  “ (qn > 0) ”
  &&  “ ((qn + limb_cnt ) = (Zabs (un))) ”
  &&  “ (((@Zlength Z) (l)) = (qn + limb_cnt )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_size = un) ”
  &&  “ (u__mp_alloc = (Z.max (qn) (cap))) ”
  &&  “ (u__mp_d = qp) ”
  &&  (UIntArray.full qp (qn + limb_cnt ) l )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
.

Definition mpz_div_q_2exp_partial_solve_wit_5 := mpz_div_q_2exp_partial_solve_wit_5_pure -> mpz_div_q_2exp_partial_solve_wit_5_aux.

Definition mpz_div_q_2exp_partial_solve_wit_6 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : (((@Zlength Z) (l_out)) = qn)) (PreH2 : (list_within_bound UINT_MOD l_out )) (PreH3 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH4 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH5 : (bit_index_2 <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH11 : (bit_index_2 >= 0)) (PreH12 : (bit_index_2 < 32)) (PreH13 : (un <> 0)) (PreH14 : ((Zabs (un)) <= cap)) (PreH15 : (cap >= 0)) (PreH16 : (cap <= INT_MAX)) (PreH17 : (same_sign z un )) (PreH18 : (adjust = 0)) (PreH19 : (limb_cnt = (bit_index ÷ 32 ))) (PreH20 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH21 : (qn > 0)) (PreH22 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH23 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH24 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH25 : (list_within_bound UINT_MOD l )) (PreH26 : ((last (l) (1)) >= 1)) (PreH27 : (u__mp_size = un)) (PreH28 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH29 : (u__mp_d = qp)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (((@Zlength Z) (l_out)) = qn) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) )) ”
  &&  “ (bit_index_2 <> 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ (bit_index_2 = (bit_index % ( 32 ) )) ”
  &&  “ (bit_index_2 >= 0) ”
  &&  “ (bit_index_2 < 32) ”
  &&  “ (un <> 0) ”
  &&  “ ((Zabs (un)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z un ) ”
  &&  “ (adjust = 0) ”
  &&  “ (limb_cnt = (bit_index ÷ 32 )) ”
  &&  “ (qn = ((Zabs (un)) - limb_cnt )) ”
  &&  “ (qn > 0) ”
  &&  “ ((qn + limb_cnt ) = (Zabs (un))) ”
  &&  “ (((@Zlength Z) (l)) = (qn + limb_cnt )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_size = un) ”
  &&  “ (u__mp_alloc = (Z.max (qn) (cap))) ”
  &&  “ (u__mp_d = qp) ”
  &&  (((qp + ((qn - 1 ) * sizeof(UINT)))) # UInt  |-> (Znth ((qn - 1 ) - 0 ) l_out 0))
  **  (UIntArray.missing_i qp (qn - 1 ) 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
.

Definition mpz_div_q_2exp_partial_solve_wit_7_pure :=
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 = 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH7 : (bit_index_2 >= 0)) (PreH8 : (bit_index_2 < 32)) (PreH9 : (un <> 0)) (PreH10 : ((Zabs (un)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z un )) (PreH14 : (adjust = 0)) (PreH15 : (limb_cnt = (bit_index ÷ 32 ))) (PreH16 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH17 : (qn > 0)) (PreH18 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH19 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH20 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH21 : (list_within_bound UINT_MOD l )) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_size = un)) (PreH24 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH25 : (u__mp_d = qp)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((bit_index ÷ 32 ) >= 0) ”
) \/
(
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 <= UINT64_MAX)) (PreH2 : (u__mp_alloc <= INT_MAX)) (PreH3 : (u__mp_size <= INT_MAX)) (PreH4 : (qn <= INT_MAX)) (PreH5 : (limb_cnt <= INT_MAX)) (PreH6 : (adjust <= INT_MAX)) (PreH7 : (un <= INT_MAX)) (PreH8 : (mode <= INT_MAX)) (PreH9 : (u__mp_alloc >= INT_MIN)) (PreH10 : (u__mp_size >= INT_MIN)) (PreH11 : (qn >= INT_MIN)) (PreH12 : (limb_cnt >= INT_MIN)) (PreH13 : (adjust >= INT_MIN)) (PreH14 : (un >= INT_MIN)) (PreH15 : (mode >= INT_MIN)) (PreH16 : (bit_index_2 = 0)) (PreH17 : (q = u)) (PreH18 : (mode = 2)) (PreH19 : (bit_index >= 0)) (PreH20 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH21 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH22 : (bit_index_2 >= 0)) (PreH23 : (bit_index_2 < 32)) (PreH24 : (un <> 0)) (PreH25 : ((Zabs (un)) <= cap)) (PreH26 : (cap >= 0)) (PreH27 : (cap <= INT_MAX)) (PreH28 : (same_sign z un )) (PreH29 : (adjust = 0)) (PreH30 : (limb_cnt = (bit_index ÷ 32 ))) (PreH31 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH32 : (qn > 0)) (PreH33 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH34 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH35 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH36 : (list_within_bound UINT_MOD l )) (PreH37 : ((last (l) (1)) >= 1)) (PreH38 : (u__mp_size = un)) (PreH39 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH40 : (u__mp_d = qp)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((bit_index ÷ 32 ) >= 0) ”
).

Definition mpz_div_q_2exp_partial_solve_wit_7_pure_split_goal_1 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 <= UINT64_MAX)) (PreH2 : (u__mp_alloc <= INT_MAX)) (PreH3 : (u__mp_size <= INT_MAX)) (PreH4 : (qn <= INT_MAX)) (PreH5 : (limb_cnt <= INT_MAX)) (PreH6 : (adjust <= INT_MAX)) (PreH7 : (un <= INT_MAX)) (PreH8 : (mode <= INT_MAX)) (PreH9 : (u__mp_alloc >= INT_MIN)) (PreH10 : (u__mp_size >= INT_MIN)) (PreH11 : (qn >= INT_MIN)) (PreH12 : (limb_cnt >= INT_MIN)) (PreH13 : (adjust >= INT_MIN)) (PreH14 : (un >= INT_MIN)) (PreH15 : (mode >= INT_MIN)) (PreH16 : (bit_index_2 = 0)) (PreH17 : (q = u)) (PreH18 : (mode = 2)) (PreH19 : (bit_index >= 0)) (PreH20 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH21 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH22 : (bit_index_2 >= 0)) (PreH23 : (bit_index_2 < 32)) (PreH24 : (un <> 0)) (PreH25 : ((Zabs (un)) <= cap)) (PreH26 : (cap >= 0)) (PreH27 : (cap <= INT_MAX)) (PreH28 : (same_sign z un )) (PreH29 : (adjust = 0)) (PreH30 : (limb_cnt = (bit_index ÷ 32 ))) (PreH31 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH32 : (qn > 0)) (PreH33 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH34 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH35 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH36 : (list_within_bound UINT_MOD l )) (PreH37 : ((last (l) (1)) >= 1)) (PreH38 : (u__mp_size = un)) (PreH39 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH40 : (u__mp_d = qp)),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "mode" ) )) # Int  |-> mode)
  **  ((( &( "bit_index" ) )) # UInt64  |-> bit_index_2)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "adjust" ) )) # Int  |-> adjust)
  **  ((( &( "limb_cnt" ) )) # Int  |-> limb_cnt)
  **  ((( &( "qn" ) )) # Int  |-> qn)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  ((( &( "qp" ) )) # Ptr  |-> qp)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((bit_index ÷ 32 ) >= 0) ”
.

Definition mpz_div_q_2exp_partial_solve_wit_7_aux :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 = 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH7 : (bit_index_2 >= 0)) (PreH8 : (bit_index_2 < 32)) (PreH9 : (un <> 0)) (PreH10 : ((Zabs (un)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z un )) (PreH14 : (adjust = 0)) (PreH15 : (limb_cnt = (bit_index ÷ 32 ))) (PreH16 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH17 : (qn > 0)) (PreH18 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH19 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH20 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH21 : (list_within_bound UINT_MOD l )) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_size = un)) (PreH24 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH25 : (u__mp_d = qp)),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.full qp (qn + limb_cnt ) l )
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (qn >= 0) ”
  &&  “ ((qn + limb_cnt ) <= INT_MAX) ”
  &&  “ (limb_cnt >= 0) ”
  &&  “ ((u__mp_d + (limb_cnt * sizeof(UINT))) = (qp + (limb_cnt * sizeof(UINT)))) ”
  &&  “ (((@Zlength Z) (l)) = (qn + limb_cnt )) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (bit_index_2 = 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ (bit_index_2 = (bit_index % ( 32 ) )) ”
  &&  “ (bit_index_2 >= 0) ”
  &&  “ (bit_index_2 < 32) ”
  &&  “ (un <> 0) ”
  &&  “ ((Zabs (un)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z un ) ”
  &&  “ (adjust = 0) ”
  &&  “ (limb_cnt = (bit_index ÷ 32 )) ”
  &&  “ (qn = ((Zabs (un)) - limb_cnt )) ”
  &&  “ (qn > 0) ”
  &&  “ ((qn + limb_cnt ) = (Zabs (un))) ”
  &&  “ (((@Zlength Z) (l)) = (qn + limb_cnt )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_size = un) ”
  &&  “ (u__mp_alloc = (Z.max (qn) (cap))) ”
  &&  “ (u__mp_d = qp) ”
  &&  (UIntArray.full qp (qn + limb_cnt ) l )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
.

Definition mpz_div_q_2exp_partial_solve_wit_7 := mpz_div_q_2exp_partial_solve_wit_7_pure -> mpz_div_q_2exp_partial_solve_wit_7_aux.

Definition mpz_div_q_2exp_partial_solve_wit_8 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH2 : (mode <> 1)) (PreH3 : (size > 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0) ”
  &&  “ (mode <> 1) ”
  &&  “ (size > 0) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (size <> 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
.

Definition mpz_div_q_2exp_partial_solve_wit_9 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0)) (PreH2 : (mode <> 0)) (PreH3 : (size <= 0)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (size <> 0)) (PreH6 : (q = u)) (PreH7 : (mode = 2)) (PreH8 : (bit_index >= 0)) (PreH9 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH10 : ((Zabs (size)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z size )),
  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ ((retval - (signed_last_nbits ((bit_index ÷ 32 )) (32)) ) <= 0) ”
  &&  “ (mode <> 0) ”
  &&  “ (size <= 0) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (size <> 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
.

Definition mpz_div_q_2exp_partial_solve_wit_10 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : ((Znth ((qn - 1 ) - 0 ) l_out 0) <> 0)) (PreH2 : (((@Zlength Z) (l_out)) = qn)) (PreH3 : (list_within_bound UINT_MOD l_out )) (PreH4 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH6 : (bit_index_2 <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH12 : (bit_index_2 >= 0)) (PreH13 : (bit_index_2 < 32)) (PreH14 : (un <> 0)) (PreH15 : ((Zabs (un)) <= cap)) (PreH16 : (cap >= 0)) (PreH17 : (cap <= INT_MAX)) (PreH18 : (same_sign z un )) (PreH19 : (adjust = 0)) (PreH20 : (limb_cnt = (bit_index ÷ 32 ))) (PreH21 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH22 : (qn > 0)) (PreH23 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH24 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH25 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH26 : (list_within_bound UINT_MOD l )) (PreH27 : ((last (l) (1)) >= 1)) (PreH28 : (u__mp_size = un)) (PreH29 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH30 : (u__mp_d = qp)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((Znth ((qn - 1 ) - 0 ) l_out 0) <> 0) ”
  &&  “ (((@Zlength Z) (l_out)) = qn) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) )) ”
  &&  “ (bit_index_2 <> 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ (bit_index_2 = (bit_index % ( 32 ) )) ”
  &&  “ (bit_index_2 >= 0) ”
  &&  “ (bit_index_2 < 32) ”
  &&  “ (un <> 0) ”
  &&  “ ((Zabs (un)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z un ) ”
  &&  “ (adjust = 0) ”
  &&  “ (limb_cnt = (bit_index ÷ 32 )) ”
  &&  “ (qn = ((Zabs (un)) - limb_cnt )) ”
  &&  “ (qn > 0) ”
  &&  “ ((qn + limb_cnt ) = (Zabs (un))) ”
  &&  “ (((@Zlength Z) (l)) = (qn + limb_cnt )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_size = un) ”
  &&  “ (u__mp_alloc = (Z.max (qn) (cap))) ”
  &&  “ (u__mp_d = qp) ”
  &&  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
.

Definition mpz_div_q_2exp_partial_solve_wit_11 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z) (retval: Z) (l_out: (@list Z))  (PreH1 : ((Znth ((qn - 1 ) - 0 ) l_out 0) = 0)) (PreH2 : (((@Zlength Z) (l_out)) = qn)) (PreH3 : (list_within_bound UINT_MOD l_out )) (PreH4 : (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32)))) (PreH5 : ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) ))) (PreH6 : (bit_index_2 <> 0)) (PreH7 : (q = u)) (PreH8 : (mode = 2)) (PreH9 : (bit_index >= 0)) (PreH10 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH11 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH12 : (bit_index_2 >= 0)) (PreH13 : (bit_index_2 < 32)) (PreH14 : (un <> 0)) (PreH15 : ((Zabs (un)) <= cap)) (PreH16 : (cap >= 0)) (PreH17 : (cap <= INT_MAX)) (PreH18 : (same_sign z un )) (PreH19 : (adjust = 0)) (PreH20 : (limb_cnt = (bit_index ÷ 32 ))) (PreH21 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH22 : (qn > 0)) (PreH23 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH24 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH25 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH26 : (list_within_bound UINT_MOD l )) (PreH27 : ((last (l) (1)) >= 1)) (PreH28 : (u__mp_size = un)) (PreH29 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH30 : (u__mp_d = qp)),
  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ ((Znth ((qn - 1 ) - 0 ) l_out 0) = 0) ”
  &&  “ (((@Zlength Z) (l_out)) = qn) ”
  &&  “ (list_within_bound UINT_MOD l_out ) ”
  &&  “ (retval = (unsigned_last_nbits ((((@Znth Z) (limb_cnt) (l) (0)) * (Z.pow (2) ((32 - bit_index_2 ))) )) (32))) ”
  &&  “ ((list_to_Z (UINT_MOD) (((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)))) = (((list_to_Z (UINT_MOD) (l_out)) * (Z.pow (2) (bit_index_2)) ) + (retval ÷ (Z.pow (2) ((32 - bit_index_2 ))) ) )) ”
  &&  “ (bit_index_2 <> 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ (bit_index_2 = (bit_index % ( 32 ) )) ”
  &&  “ (bit_index_2 >= 0) ”
  &&  “ (bit_index_2 < 32) ”
  &&  “ (un <> 0) ”
  &&  “ ((Zabs (un)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z un ) ”
  &&  “ (adjust = 0) ”
  &&  “ (limb_cnt = (bit_index ÷ 32 )) ”
  &&  “ (qn = ((Zabs (un)) - limb_cnt )) ”
  &&  “ (qn > 0) ”
  &&  “ ((qn + limb_cnt ) = (Zabs (un))) ”
  &&  “ (((@Zlength Z) (l)) = (qn + limb_cnt )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_size = un) ”
  &&  “ (u__mp_alloc = (Z.max (qn) (cap))) ”
  &&  “ (u__mp_d = qp) ”
  &&  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.seg qp 0 qn l_out )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
.

Definition mpz_div_q_2exp_partial_solve_wit_12 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (mode: Z) (l: (@list Z)) (cap: Z) (bit_index_2: Z) (un: Z) (adjust: Z) (limb_cnt: Z) (qn: Z) (u__mp_size: Z) (u__mp_alloc: Z) (u__mp_d: Z) (qp: Z)  (PreH1 : (bit_index_2 = 0)) (PreH2 : (q = u)) (PreH3 : (mode = 2)) (PreH4 : (bit_index >= 0)) (PreH5 : ((bit_index ÷ 32 ) <= INT_MAX)) (PreH6 : (bit_index_2 = (bit_index % ( 32 ) ))) (PreH7 : (bit_index_2 >= 0)) (PreH8 : (bit_index_2 < 32)) (PreH9 : (un <> 0)) (PreH10 : ((Zabs (un)) <= cap)) (PreH11 : (cap >= 0)) (PreH12 : (cap <= INT_MAX)) (PreH13 : (same_sign z un )) (PreH14 : (adjust = 0)) (PreH15 : (limb_cnt = (bit_index ÷ 32 ))) (PreH16 : (qn = ((Zabs (un)) - limb_cnt ))) (PreH17 : (qn > 0)) (PreH18 : ((qn + limb_cnt ) = (Zabs (un)))) (PreH19 : (((@Zlength Z) (l)) = (qn + limb_cnt ))) (PreH20 : ((list_to_Z (UINT_MOD) (l)) = (Zabs (z)))) (PreH21 : (list_within_bound UINT_MOD l )) (PreH22 : ((last (l) (1)) >= 1)) (PreH23 : (u__mp_size = un)) (PreH24 : (u__mp_alloc = (Z.max (qn) (cap)))) (PreH25 : (u__mp_d = qp)),
  (UIntArray.seg qp 0 qn ((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)) )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> u__mp_size)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
|--
  “ (bit_index_2 = 0) ”
  &&  “ (q = u) ”
  &&  “ (mode = 2) ”
  &&  “ (bit_index >= 0) ”
  &&  “ ((bit_index ÷ 32 ) <= INT_MAX) ”
  &&  “ (bit_index_2 = (bit_index % ( 32 ) )) ”
  &&  “ (bit_index_2 >= 0) ”
  &&  “ (bit_index_2 < 32) ”
  &&  “ (un <> 0) ”
  &&  “ ((Zabs (un)) <= cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (same_sign z un ) ”
  &&  “ (adjust = 0) ”
  &&  “ (limb_cnt = (bit_index ÷ 32 )) ”
  &&  “ (qn = ((Zabs (un)) - limb_cnt )) ”
  &&  “ (qn > 0) ”
  &&  “ ((qn + limb_cnt ) = (Zabs (un))) ”
  &&  “ (((@Zlength Z) (l)) = (qn + limb_cnt )) ”
  &&  “ ((list_to_Z (UINT_MOD) (l)) = (Zabs (z))) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ ((last (l) (1)) >= 1) ”
  &&  “ (u__mp_size = un) ”
  &&  “ (u__mp_alloc = (Z.max (qn) (cap))) ”
  &&  “ (u__mp_d = qp) ”
  &&  ((&(((RE_const (q) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.seg qp 0 qn ((@sublist Z) (limb_cnt) ((limb_cnt + qn )) (l)) )
  **  (UIntArray.seg qp qn (qn + limb_cnt ) ((@sublist Z) (qn) ((qn + limb_cnt )) (l)) )
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> u__mp_alloc)
  **  ((&(((RE_const (u) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> u__mp_d)
  **  (UIntArray.undef_seg qp (qn + limb_cnt ) (Z.max (qn) (cap)) )
.

Definition mpz_div_q_2exp_partial_solve_wit_13 :=
forall (z: Z) (q: Z) (u: Z) (bit_index: Z) (un: Z)  (PreH1 : (q = u)) (PreH2 : (bit_index >= 0)) (PreH3 : (un < 0)) (PreH4 : (same_sign z un )),
  (store_Z q (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) )
|--
  “ (q = q) ”
  &&  “ (q = u) ”
  &&  “ (bit_index >= 0) ”
  &&  “ (un < 0) ”
  &&  “ (same_sign z un ) ”
  &&  (store_Z q (Z.quot ((Zabs (z))) ((Z.pow (2) (bit_index)))) )
.

(*----- Function mpz_tdiv_q_2exp -----*)

Definition mpz_tdiv_q_2exp_safety_wit_1 :=
forall (z: Z) (r: Z) (u: Z) (cnt: Z)  (PreH1 : (r = u)) (PreH2 : (cnt >= 0)) (PreH3 : ((cnt ÷ 32 ) <= INT_MAX)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "cnt" ) )) # UInt64  |-> cnt)
  **  (store_Z r z )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mpz_tdiv_q_2exp_return_wit_1 :=
forall (z: Z) (r: Z) (u: Z) (cnt: Z)  (PreH1 : (r = u)) (PreH2 : (r = u)) (PreH3 : (cnt >= 0)) (PreH4 : ((cnt ÷ 32 ) <= INT_MAX)),
  (store_Z r (Z.quot (z) ((Z.pow (2) (cnt)))) )
|--
  “ (r = u) ”
  &&  (store_Z r (Z.quot (z) ((Z.pow (2) (cnt)))) )
.

Definition mpz_tdiv_q_2exp_partial_solve_wit_1 :=
forall (z: Z) (r: Z) (u: Z) (cnt: Z)  (PreH1 : (r = u)) (PreH2 : (cnt >= 0)) (PreH3 : ((cnt ÷ 32 ) <= INT_MAX)),
  (store_Z r z )
|--
  “ (r = u) ”
  &&  “ (2 = 2) ”
  &&  “ (cnt >= 0) ”
  &&  “ ((cnt ÷ 32 ) <= INT_MAX) ”
  &&  “ (r = u) ”
  &&  “ (cnt >= 0) ”
  &&  “ ((cnt ÷ 32 ) <= INT_MAX) ”
  &&  (store_Z r z )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_div_q_2exp_safety_wit_1 : mpz_div_q_2exp_safety_wit_1.
Axiom proof_of_mpz_div_q_2exp_safety_wit_2 : mpz_div_q_2exp_safety_wit_2.
Axiom proof_of_mpz_div_q_2exp_safety_wit_3 : mpz_div_q_2exp_safety_wit_3.
Axiom proof_of_mpz_div_q_2exp_safety_wit_4 : mpz_div_q_2exp_safety_wit_4.
Axiom proof_of_mpz_div_q_2exp_safety_wit_5 : mpz_div_q_2exp_safety_wit_5.
Axiom proof_of_mpz_div_q_2exp_safety_wit_6 : mpz_div_q_2exp_safety_wit_6.
Axiom proof_of_mpz_div_q_2exp_safety_wit_7 : mpz_div_q_2exp_safety_wit_7.
Axiom proof_of_mpz_div_q_2exp_safety_wit_8 : mpz_div_q_2exp_safety_wit_8.
Axiom proof_of_mpz_div_q_2exp_safety_wit_9 : mpz_div_q_2exp_safety_wit_9.
Axiom proof_of_mpz_div_q_2exp_safety_wit_10 : mpz_div_q_2exp_safety_wit_10.
Axiom proof_of_mpz_div_q_2exp_safety_wit_11 : mpz_div_q_2exp_safety_wit_11.
Axiom proof_of_mpz_div_q_2exp_safety_wit_12 : mpz_div_q_2exp_safety_wit_12.
Axiom proof_of_mpz_div_q_2exp_safety_wit_13 : mpz_div_q_2exp_safety_wit_13.
Axiom proof_of_mpz_div_q_2exp_safety_wit_14 : mpz_div_q_2exp_safety_wit_14.
Axiom proof_of_mpz_div_q_2exp_safety_wit_15 : mpz_div_q_2exp_safety_wit_15.
Axiom proof_of_mpz_div_q_2exp_safety_wit_16 : mpz_div_q_2exp_safety_wit_16.
Axiom proof_of_mpz_div_q_2exp_safety_wit_17 : mpz_div_q_2exp_safety_wit_17.
Axiom proof_of_mpz_div_q_2exp_safety_wit_18 : mpz_div_q_2exp_safety_wit_18.
Axiom proof_of_mpz_div_q_2exp_safety_wit_19 : mpz_div_q_2exp_safety_wit_19.
Axiom proof_of_mpz_div_q_2exp_safety_wit_20 : mpz_div_q_2exp_safety_wit_20.
Axiom proof_of_mpz_div_q_2exp_safety_wit_21 : mpz_div_q_2exp_safety_wit_21.
Axiom proof_of_mpz_div_q_2exp_safety_wit_22 : mpz_div_q_2exp_safety_wit_22.
Axiom proof_of_mpz_div_q_2exp_safety_wit_23 : mpz_div_q_2exp_safety_wit_23.
Axiom proof_of_mpz_div_q_2exp_safety_wit_24 : mpz_div_q_2exp_safety_wit_24.
Axiom proof_of_mpz_div_q_2exp_safety_wit_25 : mpz_div_q_2exp_safety_wit_25.
Axiom proof_of_mpz_div_q_2exp_safety_wit_26 : mpz_div_q_2exp_safety_wit_26.
Axiom proof_of_mpz_div_q_2exp_safety_wit_27 : mpz_div_q_2exp_safety_wit_27.
Axiom proof_of_mpz_div_q_2exp_safety_wit_28 : mpz_div_q_2exp_safety_wit_28.
Axiom proof_of_mpz_div_q_2exp_safety_wit_29 : mpz_div_q_2exp_safety_wit_29.
Axiom proof_of_mpz_div_q_2exp_safety_wit_30 : mpz_div_q_2exp_safety_wit_30.
Axiom proof_of_mpz_div_q_2exp_safety_wit_31 : mpz_div_q_2exp_safety_wit_31.
Axiom proof_of_mpz_div_q_2exp_safety_wit_32 : mpz_div_q_2exp_safety_wit_32.
Axiom proof_of_mpz_div_q_2exp_safety_wit_33 : mpz_div_q_2exp_safety_wit_33.
Axiom proof_of_mpz_div_q_2exp_safety_wit_34 : mpz_div_q_2exp_safety_wit_34.
Axiom proof_of_mpz_div_q_2exp_entail_wit_1 : mpz_div_q_2exp_entail_wit_1.
Axiom proof_of_mpz_div_q_2exp_entail_wit_2_1 : mpz_div_q_2exp_entail_wit_2_1.
Axiom proof_of_mpz_div_q_2exp_entail_wit_2_2 : mpz_div_q_2exp_entail_wit_2_2.
Axiom proof_of_mpz_div_q_2exp_entail_wit_3_1 : mpz_div_q_2exp_entail_wit_3_1.
Axiom proof_of_mpz_div_q_2exp_entail_wit_3_2 : mpz_div_q_2exp_entail_wit_3_2.
Axiom proof_of_mpz_div_q_2exp_entail_wit_3_3 : mpz_div_q_2exp_entail_wit_3_3.
Axiom proof_of_mpz_div_q_2exp_entail_wit_3_4 : mpz_div_q_2exp_entail_wit_3_4.
Axiom proof_of_mpz_div_q_2exp_return_wit_1 : mpz_div_q_2exp_return_wit_1.
Axiom proof_of_mpz_div_q_2exp_return_wit_2 : mpz_div_q_2exp_return_wit_2.
Axiom proof_of_mpz_div_q_2exp_return_wit_3 : mpz_div_q_2exp_return_wit_3.
Axiom proof_of_mpz_div_q_2exp_return_wit_4 : mpz_div_q_2exp_return_wit_4.
Axiom proof_of_mpz_div_q_2exp_return_wit_5 : mpz_div_q_2exp_return_wit_5.
Axiom proof_of_mpz_div_q_2exp_return_wit_6 : mpz_div_q_2exp_return_wit_6.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_1 : mpz_div_q_2exp_partial_solve_wit_1.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_2_pure : mpz_div_q_2exp_partial_solve_wit_2_pure.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_2 : mpz_div_q_2exp_partial_solve_wit_2.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_3_pure : mpz_div_q_2exp_partial_solve_wit_3_pure.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_3 : mpz_div_q_2exp_partial_solve_wit_3.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_4_pure : mpz_div_q_2exp_partial_solve_wit_4_pure.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_4 : mpz_div_q_2exp_partial_solve_wit_4.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_5_pure : mpz_div_q_2exp_partial_solve_wit_5_pure.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_5 : mpz_div_q_2exp_partial_solve_wit_5.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_6 : mpz_div_q_2exp_partial_solve_wit_6.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_7_pure : mpz_div_q_2exp_partial_solve_wit_7_pure.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_7 : mpz_div_q_2exp_partial_solve_wit_7.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_8 : mpz_div_q_2exp_partial_solve_wit_8.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_9 : mpz_div_q_2exp_partial_solve_wit_9.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_10 : mpz_div_q_2exp_partial_solve_wit_10.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_11 : mpz_div_q_2exp_partial_solve_wit_11.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_12 : mpz_div_q_2exp_partial_solve_wit_12.
Axiom proof_of_mpz_div_q_2exp_partial_solve_wit_13 : mpz_div_q_2exp_partial_solve_wit_13.
Axiom proof_of_mpz_tdiv_q_2exp_safety_wit_1 : mpz_tdiv_q_2exp_safety_wit_1.
Axiom proof_of_mpz_tdiv_q_2exp_return_wit_1 : mpz_tdiv_q_2exp_return_wit_1.
Axiom proof_of_mpz_tdiv_q_2exp_partial_solve_wit_1 : mpz_tdiv_q_2exp_partial_solve_wit_1.

End VC_Correct.
