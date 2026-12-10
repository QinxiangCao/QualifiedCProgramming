From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_abs.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  (“ (rop = op) ”
  &&  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  (“ (rop = op) ”
  &&  (store_Z op (Zabs (z)) )))
  F.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  ((store_Z rop old )
  **  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  ((store_Z rop (Zabs (z)) )
  **  (store_Z op z )))
  F.
End mpz_abs.
Module mpz_set.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  ((store_Z rop old )
  **  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  ((store_Z rop z )
  **  (store_Z op z )))
  F.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  (“ (rop = op) ”
  &&  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  (“ (rop = op) ”
  &&  (store_Z op z )))
  F.
End mpz_set.
Module gmp_abs.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Zabs (x))) ”
  &&  emp))
  F.
End gmp_abs.
End Specs.

Module FnPtrSpec.
Module mpz_abs.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_abs" ) ) Specs.mpz_abs.eq.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_abs" ) ) Specs.mpz_abs.neq.
End mpz_abs.
Module mpz_set.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.eq.
End mpz_set.
Module gmp_abs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End gmp_abs.
End FnPtrSpec.

(*----- Function mpz_abs -----*)

Definition mpz_abs_entail_wit_1_eq :=
(
forall (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)) (PreH2 : (rop = op)),
  (store_Z op z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (rop = op) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
) \/
(
forall (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)) (PreH2 : (rop = op)),
  (store_Z op z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (rop = op) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
).

Definition mpz_abs_entail_wit_2_neq :=
forall (z: Z) (rop: Z) (op: Z) ,
  (store_Z rop z )
  **  (store_Z op z )
|--
  EX (rptr: Z)  (rsize: Z)  (rcap: Z)  (optr: Z)  (osize: Z)  (ocap: Z) ,
  “ (same_sign z rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign z osize ) ”
  &&  “ ((Zabs (osize)) <= ocap) ”
  &&  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
.

Definition mpz_abs_return_wit_1_eq :=
(
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (rop = op)) (PreH3 : (same_sign z size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> retval)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (rop = op) ”
  &&  (store_Z op (Zabs (z)) )
) \/
(
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (rop = op)) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> retval)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  (store_Z op (Zabs (z)) )
).

Definition mpz_abs_return_wit_1_eq_split_goal_spatial :=
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Zabs (size)))) (PreH6 : (rop = op)) (PreH7 : (same_sign z size )) (PreH8 : ((Zabs (size)) <= cap)),
  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> retval)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  (store_Z op (Zabs (z)) )
.

Definition mpz_abs_return_wit_2_neq :=
(
forall (z: Z) (rop: Z) (op: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (rsize)))) (PreH2 : (same_sign z rsize )) (PreH3 : ((Zabs (rsize)) <= rcap)) (PreH4 : (same_sign z osize )) (PreH5 : ((Zabs (osize)) <= ocap)),
  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> retval)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
|--
  (store_Z rop (Zabs (z)) )
  **  (store_Z op z )
) \/
(
forall (z: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (rsize)))) (PreH2 : (same_sign z rsize )) (PreH3 : ((Zabs (rsize)) <= rcap)) (PreH4 : (same_sign z osize )) (PreH5 : ((Zabs (osize)) <= ocap)),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
|--
  “ ((Zabs (retval)) <= rcap) ”
  &&  “ (same_sign (Zabs (z)) retval ) ”
  &&  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg rptr (Zabs (retval)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs ((Zabs (z)))) (Zabs (retval)) )
).

Definition mpz_abs_return_wit_2_neq_split_goal_1 :=
forall (z: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (rsize)))) (PreH2 : (same_sign z rsize )) (PreH3 : ((Zabs (rsize)) <= rcap)) (PreH4 : (same_sign z osize )) (PreH5 : ((Zabs (osize)) <= ocap)),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
|--
  “ ((Zabs (retval)) <= rcap) ”
.

Definition mpz_abs_return_wit_2_neq_split_goal_2 :=
forall (z: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (rsize)))) (PreH2 : (same_sign z rsize )) (PreH3 : ((Zabs (rsize)) <= rcap)) (PreH4 : (same_sign z osize )) (PreH5 : ((Zabs (osize)) <= ocap)),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
|--
  “ (same_sign (Zabs (z)) retval ) ”
.

Definition mpz_abs_return_wit_2_neq_split_goal_spatial :=
forall (z: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (rsize)))) (PreH2 : (same_sign z rsize )) (PreH3 : ((Zabs (rsize)) <= rcap)) (PreH4 : (same_sign z osize )) (PreH5 : ((Zabs (osize)) <= ocap)),
  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
|--
  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg rptr (Zabs (retval)) rcap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs ((Zabs (z)))) (Zabs (retval)) )
.

Definition mpz_abs_partial_solve_wit_1_eq :=
forall (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)),
  (store_Z op z )
|--
  “ (rop = op) ”
  &&  “ (rop = op) ”
  &&  (store_Z op z )
.

Definition mpz_abs_partial_solve_wit_2_neq :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) ,
  (store_Z rop old )
  **  (store_Z op z )
|--
  (store_Z rop old )
  **  (store_Z op z )
.

Definition mpz_abs_partial_solve_wit_3_eq_pure :=
(
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (rop = op)) (PreH2 : (same_sign z size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
) \/
(
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (rop = op)) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (INT_MIN < size) ”
).

Definition mpz_abs_partial_solve_wit_3_eq_pure_split_goal_1 :=
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (rop = op)) (PreH6 : (same_sign z size )) (PreH7 : ((Zabs (size)) <= cap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (INT_MIN < size) ”
.

Definition mpz_abs_partial_solve_wit_3_eq_aux :=
forall (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (rop = op)) (PreH2 : (same_sign z size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
|--
  “ (INT_MIN < size) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (rop = op) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
.

Definition mpz_abs_partial_solve_wit_3_eq := mpz_abs_partial_solve_wit_3_eq_pure -> mpz_abs_partial_solve_wit_3_eq_aux.

Definition mpz_abs_partial_solve_wit_4_neq_pure :=
(
forall (z: Z) (rop: Z) (op: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
|--
  “ (rsize <= INT_MAX) ”
  &&  “ (INT_MIN < rsize) ”
) \/
(
forall (z: Z) (rop: Z) (op: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (ocap <= INT_MAX)) (PreH2 : (osize <= INT_MAX)) (PreH3 : (rcap <= INT_MAX)) (PreH4 : (rsize <= INT_MAX)) (PreH5 : (ocap >= INT_MIN)) (PreH6 : (osize >= INT_MIN)) (PreH7 : (rcap >= INT_MIN)) (PreH8 : (rsize >= INT_MIN)) (PreH9 : (same_sign z rsize )) (PreH10 : ((Zabs (rsize)) <= rcap)) (PreH11 : (same_sign z osize )) (PreH12 : ((Zabs (osize)) <= ocap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
|--
  “ (INT_MIN < rsize) ”
).

Definition mpz_abs_partial_solve_wit_4_neq_pure_split_goal_1 :=
forall (z: Z) (rop: Z) (op: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (ocap <= INT_MAX)) (PreH2 : (osize <= INT_MAX)) (PreH3 : (rcap <= INT_MAX)) (PreH4 : (rsize <= INT_MAX)) (PreH5 : (ocap >= INT_MIN)) (PreH6 : (osize >= INT_MIN)) (PreH7 : (rcap >= INT_MIN)) (PreH8 : (rsize >= INT_MIN)) (PreH9 : (same_sign z rsize )) (PreH10 : ((Zabs (rsize)) <= rcap)) (PreH11 : (same_sign z osize )) (PreH12 : ((Zabs (osize)) <= ocap)),
  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
|--
  “ (INT_MIN < rsize) ”
.

Definition mpz_abs_partial_solve_wit_4_neq_aux :=
forall (z: Z) (rop: Z) (op: Z) (rptr: Z) (rsize: Z) (rcap: Z) (optr: Z) (osize: Z) (ocap: Z)  (PreH1 : (same_sign z rsize )) (PreH2 : ((Zabs (rsize)) <= rcap)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)),
  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
|--
  “ (INT_MIN < rsize) ”
  &&  “ (rsize <= INT_MAX) ”
  &&  “ (same_sign z rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign z osize ) ”
  &&  “ ((Zabs (osize)) <= ocap) ”
  &&  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (z)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg optr (Zabs (osize)) ocap )
.

Definition mpz_abs_partial_solve_wit_4_neq := mpz_abs_partial_solve_wit_4_neq_pure -> mpz_abs_partial_solve_wit_4_neq_aux.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_abs_entail_wit_1_eq : mpz_abs_entail_wit_1_eq.
Axiom proof_of_mpz_abs_entail_wit_2_neq : mpz_abs_entail_wit_2_neq.
Axiom proof_of_mpz_abs_return_wit_1_eq : mpz_abs_return_wit_1_eq.
Axiom proof_of_mpz_abs_return_wit_2_neq : mpz_abs_return_wit_2_neq.
Axiom proof_of_mpz_abs_partial_solve_wit_1_eq : mpz_abs_partial_solve_wit_1_eq.
Axiom proof_of_mpz_abs_partial_solve_wit_2_neq : mpz_abs_partial_solve_wit_2_neq.
Axiom proof_of_mpz_abs_partial_solve_wit_3_eq_pure : mpz_abs_partial_solve_wit_3_eq_pure.
Axiom proof_of_mpz_abs_partial_solve_wit_3_eq : mpz_abs_partial_solve_wit_3_eq.
Axiom proof_of_mpz_abs_partial_solve_wit_4_neq_pure : mpz_abs_partial_solve_wit_4_neq_pure.
Axiom proof_of_mpz_abs_partial_solve_wit_4_neq : mpz_abs_partial_solve_wit_4_neq.

End VC_Correct.
