From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_swap.
Definition u_read0 : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z_read0 u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u m )
  **  (store_Z_read0 v n )))
  F.
Definition plain : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u m )
  **  (store_Z v n )))
  F.
End mpz_swap.
Module mp_ptr_swap.
Definition default : naive_C_Rules.Spec ([ *  * u32;  *  * u32], void)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
HoareFun ([ *  * u32;  *  * u32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Ptr  |-> px)
  **  ((y) # Ptr  |-> py)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (((x) # Ptr  |-> py)
  **  ((y) # Ptr  |-> px)))
  F.
End mp_ptr_swap.
Module int_swap.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Int  |-> px)
  **  ((y) # Int  |-> py)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (((x) # Int  |-> py)
  **  ((y) # Int  |-> px)))
  F.
End int_swap.
End Specs.

Module FnPtrSpec.
Module mpz_swap.
Definition u_read0 : Assertion :=
  func_ptr_spec ( &( "mpz_swap" ) ) Specs.mpz_swap.u_read0.
Definition plain : Assertion :=
  func_ptr_spec ( &( "mpz_swap" ) ) Specs.mpz_swap.plain.
End mpz_swap.
Module mp_ptr_swap.
Definition default : Assertion :=
  func_ptr_spec ( &( "mp_ptr_swap" ) ) Specs.mp_ptr_swap.default.
End mp_ptr_swap.
Module int_swap.
Definition default : Assertion :=
  func_ptr_spec ( &( "int_swap" ) ) Specs.int_swap.default.
End int_swap.
End FnPtrSpec.

(*----- Function mpz_swap -----*)

Definition mpz_swap_entail_wit_1_u_read0 :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) ,
  (store_Z_read0 u n )
  **  (store_Z v m )
|--
  EX (uptr: Z)  (usize: Z)  (ucap: Z)  (vptr: Z)  (vsize: Z)  (vcap: Z) ,
  “ ((Zabs (usize)) <= ucap) ”
  &&  “ (same_sign n usize ) ”
  &&  “ ((Zabs (vsize)) <= vcap) ”
  &&  “ (same_sign m vsize ) ”
  &&  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> vptr)
) \/
(
forall (n: Z) (m: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign m size )) (PreH2 : ((Zabs (size)) <= cap)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  (store_Z_read0 u n )
|--
  EX (uptr: Z)  (usize: Z)  (ucap: Z) ,
  “ ((Zabs (usize)) <= ucap) ”
  &&  “ (same_sign n usize ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (same_sign m size ) ”
  &&  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
).

Definition mpz_swap_entail_wit_2_u_read0 :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (uptr: Z) (usize: Z) (ucap: Z) (vptr: Z) (vsize: Z) (vcap: Z)  (PreH1 : ((Zabs (usize)) <= ucap)) (PreH2 : (same_sign n usize )) (PreH3 : ((Zabs (vsize)) <= vcap)) (PreH4 : (same_sign m vsize )),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
|--
  (store_Z u m )
  **  (store_Z_read0 v n )
) \/
(
forall (n: Z) (m: Z) (v: Z) (uptr: Z) (usize: Z) (ucap: Z) (vptr: Z) (vsize: Z) (vcap: Z)  (PreH1 : (ucap <= INT_MAX)) (PreH2 : (usize <= INT_MAX)) (PreH3 : (ucap >= INT_MIN)) (PreH4 : (usize >= INT_MIN)) (PreH5 : ((Zabs (usize)) <= ucap)) (PreH6 : (same_sign n usize )) (PreH7 : ((Zabs (vsize)) <= vcap)) (PreH8 : (same_sign m vsize )),
  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
|--
  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (store_Z_read0 v n )
).

Definition mpz_swap_entail_wit_2_u_read0_split_goal_spatial :=
forall (n: Z) (m: Z) (v: Z) (uptr: Z) (usize: Z) (ucap: Z) (vptr: Z) (vsize: Z) (vcap: Z)  (PreH1 : (ucap <= INT_MAX)) (PreH2 : (usize <= INT_MAX)) (PreH3 : (ucap >= INT_MIN)) (PreH4 : (usize >= INT_MIN)) (PreH5 : ((Zabs (usize)) <= ucap)) (PreH6 : (same_sign n usize )) (PreH7 : ((Zabs (vsize)) <= vcap)) (PreH8 : (same_sign m vsize )),
  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
|--
  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (store_Z_read0 v n )
.

Definition mpz_swap_return_wit_1_plain :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
|--
  (store_Z u m )
  **  (store_Z v n )
.

Definition mpz_swap_return_wit_2_u_read0 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) ,
  (store_Z u m )
  **  (store_Z_read0 v n )
|--
  (store_Z u m )
  **  (store_Z_read0 v n )
.

Definition mpz_swap_partial_solve_wit_1_plain :=
forall (n: Z) (m: Z) (u: Z) (v: Z) ,
  (store_Z u n )
  **  (store_Z v m )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z)  (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
.

Definition mpz_swap_partial_solve_wit_2_u_read0 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (uptr: Z) (usize: Z) (ucap: Z) (vptr: Z) (vsize: Z) (vcap: Z)  (PreH1 : ((Zabs (usize)) <= ucap)) (PreH2 : (same_sign n usize )) (PreH3 : ((Zabs (vsize)) <= vcap)) (PreH4 : (same_sign m vsize )),
  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> vptr)
|--
  “ ((Zabs (usize)) <= ucap) ”
  &&  “ (same_sign n usize ) ”
  &&  “ ((Zabs (vsize)) <= vcap) ”
  &&  “ (same_sign m vsize ) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> vptr)
.

Definition mpz_swap_partial_solve_wit_3_plain :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
|--
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
.

Definition mpz_swap_partial_solve_wit_4_u_read0 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (uptr: Z) (usize: Z) (ucap: Z) (vptr: Z) (vsize: Z) (vcap: Z)  (PreH1 : ((Zabs (usize)) <= ucap)) (PreH2 : (same_sign n usize )) (PreH3 : ((Zabs (vsize)) <= vcap)) (PreH4 : (same_sign m vsize )),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> vptr)
|--
  “ ((Zabs (usize)) <= ucap) ”
  &&  “ (same_sign n usize ) ”
  &&  “ ((Zabs (vsize)) <= vcap) ”
  &&  “ (same_sign m vsize ) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> vsize)
.

Definition mpz_swap_partial_solve_wit_5_plain :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign m size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
|--
  “ (same_sign m size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (m)) (Zabs (size_2)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
.

Definition mpz_swap_partial_solve_wit_6_u_read0 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (uptr: Z) (usize: Z) (ucap: Z) (vptr: Z) (vsize: Z) (vcap: Z)  (PreH1 : ((Zabs (usize)) <= ucap)) (PreH2 : (same_sign n usize )) (PreH3 : ((Zabs (vsize)) <= vcap)) (PreH4 : (same_sign m vsize )),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> vsize)
|--
  “ ((Zabs (usize)) <= ucap) ”
  &&  “ (same_sign n usize ) ”
  &&  “ ((Zabs (vsize)) <= vcap) ”
  &&  “ (same_sign m vsize ) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> usize)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> vsize)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> vptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> uptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> vcap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ucap)
  **  (mpd_store_Z_compact_read0 uptr (Zabs (n)) (Zabs (usize)) )
  **  (UIntArray.undef_seg uptr (Zmax ((Zabs (usize))) (1)) ucap )
  **  (mpd_store_Z_compact UINT_MOD vptr (Zabs (m)) (Zabs (vsize)) )
  **  (UIntArray.undef_seg vptr (Zabs (vsize)) vcap )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_swap_entail_wit_1_u_read0 : mpz_swap_entail_wit_1_u_read0.
Axiom proof_of_mpz_swap_entail_wit_2_u_read0 : mpz_swap_entail_wit_2_u_read0.
Axiom proof_of_mpz_swap_return_wit_1_plain : mpz_swap_return_wit_1_plain.
Axiom proof_of_mpz_swap_return_wit_2_u_read0 : mpz_swap_return_wit_2_u_read0.
Axiom proof_of_mpz_swap_partial_solve_wit_1_plain : mpz_swap_partial_solve_wit_1_plain.
Axiom proof_of_mpz_swap_partial_solve_wit_2_u_read0 : mpz_swap_partial_solve_wit_2_u_read0.
Axiom proof_of_mpz_swap_partial_solve_wit_3_plain : mpz_swap_partial_solve_wit_3_plain.
Axiom proof_of_mpz_swap_partial_solve_wit_4_u_read0 : mpz_swap_partial_solve_wit_4_u_read0.
Axiom proof_of_mpz_swap_partial_solve_wit_5_plain : mpz_swap_partial_solve_wit_5_plain.
Axiom proof_of_mpz_swap_partial_solve_wit_6_u_read0 : mpz_swap_partial_solve_wit_6_u_read0.

End VC_Correct.
