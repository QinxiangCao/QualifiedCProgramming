From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_set.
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
End mpz_set.
Module mrz_realloc_if.
Definition preserving : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
  fun F =>
ALL (ptr: Z),
ALL (old: Z),
ALL (cap: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct"; i32],  * u32)%ctype
  (fun '((_ as z), (_ as n)) =>
  (“ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign m old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun '((_ as z), (_ as n)) retval =>
  (EX (z__mp_alloc: Z) ,
  “ (same_sign m old ) ”
  &&  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (cap)) )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)))
  F.
End mrz_realloc_if.
Module mpn_copyi.
Definition non_alias : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
  fun F =>
ALL (val: Z),
HoareFun ([ * u32;  * u32; i32], void)%ctype
  (fun '((_ as d), ((_ as s), (_ as n))) =>
  ((mpd_store_Z UINT_MOD s val n )
  **  (UIntArray.undef_full d n )))
  (fun '((_ as d), ((_ as s), (_ as n))) (_ : unit) =>
  ((mpd_store_Z UINT_MOD s val n )
  **  (mpd_store_Z UINT_MOD d val n )))
  F.
End mpn_copyi.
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
Module mpz_set.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.eq.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End mpz_set.
Module mrz_realloc_if.
Definition preserving : Assertion :=
  func_ptr_spec ( &( "mrz_realloc_if" ) ) Specs.mrz_realloc_if.preserving.
End mrz_realloc_if.
Module mpn_copyi.
Definition non_alias : Assertion :=
  func_ptr_spec ( &( "mpn_copyi" ) ) Specs.mpn_copyi.non_alias.
End mpn_copyi.
Module gmp_abs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End gmp_abs.
End FnPtrSpec.

(*----- Function mpz_set -----*)

Definition mpz_set_safety_wit_1_eq :=
forall (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop <> op)) (PreH2 : (rop = op)),
  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  (store_Z op z )
|--
  “ False ”
.

Definition mpz_set_entail_wit_1_eq :=
forall (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)),
  (store_Z op z )
|--
  “ (rop = op) ”
  &&  (store_Z op z )
.

Definition mpz_set_entail_wit_2_neq :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) ,
  (store_Z rop old )
  **  (store_Z op z )
|--
  (store_Z rop old )
  **  (store_Z op z )
.

Definition mpz_set_entail_wit_3_neq :=
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (same_sign z size )) (PreH3 : ((Zabs (size)) <= cap)) (PreH4 : (rop <> op)),
  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z rop old )
|--
  EX (optr: Z)  (osize: Z)  (ocap: Z)  (rptr: Z)  (rsize: Z)  (rcap: Z) ,
  “ (retval = (Zabs (osize))) ”
  &&  “ (retval >= 0) ”
  &&  “ (same_sign z osize ) ”
  &&  “ ((Zabs (osize)) <= ocap) ”
  &&  “ (same_sign old rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (rop <> op) ”
  &&  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) retval )
  **  (UIntArray.undef_seg optr retval ocap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (old)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
) \/
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign old size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (rop <> op)),
  TT && emp 
|--
  “ (cap_2 >= 0) ”
  &&  “ (retval >= 0) ”
  &&  emp
).

Definition mpz_set_entail_wit_3_neq_split_goal_1 :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign old size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (rop <> op)),
  (cap_2 >= 0)
.

Definition mpz_set_entail_wit_3_neq_split_goal_2 :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign old size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign z size )) (PreH5 : ((Zabs (size)) <= cap)) (PreH6 : (rop <> op)),
  (retval >= 0)
.

Definition mpz_set_entail_wit_4_neq :=
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rsize: Z) (rcap: Z) (n: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign old rsize )) (PreH2 : (z__mp_alloc = (Z.max (n) (rcap)))) (PreH3 : (n = (Zabs (osize)))) (PreH4 : (n >= 0)) (PreH5 : (same_sign z osize )) (PreH6 : ((Zabs (osize)) <= ocap)) (PreH7 : (same_sign old rsize )) (PreH8 : ((Zabs (rsize)) <= rcap)) (PreH9 : (rcap >= 0)) (PreH10 : (rop <> op)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (old)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (n) (rcap)) )
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (UIntArray.undef_seg optr n ocap )
|--
  EX (optr_2: Z)  (osize_2: Z)  (ocap_2: Z)  (rsize_2: Z)  (rcap_2: Z)  (rop__mp_alloc: Z)  (rop__mp_d: Z) ,
  “ (n = (Zabs (osize_2))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= (Z.max (n) (rcap_2))) ”
  &&  “ (same_sign z osize_2 ) ”
  &&  “ ((Zabs (osize_2)) <= ocap_2) ”
  &&  “ (same_sign old rsize_2 ) ”
  &&  “ ((Zabs (rsize_2)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (rop__mp_alloc = (Z.max (n) (rcap_2))) ”
  &&  “ (rop__mp_d = retval) ”
  &&  “ (rop <> op) ”
  &&  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize_2)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rop__mp_alloc)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rop__mp_d)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr_2)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize_2)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap_2)
  **  (mpd_store_Z_compact UINT_MOD optr_2 (Zabs (z)) n )
  **  (UIntArray.undef_seg optr_2 n ocap_2 )
  **  (UIntArray.undef_full retval n )
  **  (UIntArray.undef_seg retval n (Z.max (n) (rcap_2)) )
) \/
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rsize: Z) (rcap: Z) (n: Z) (retval: Z) (z__mp_alloc: Z)  (PreH1 : (same_sign old rsize )) (PreH2 : (z__mp_alloc = (Z.max (n) (rcap)))) (PreH3 : (n = (Zabs (osize)))) (PreH4 : (n >= 0)) (PreH5 : (same_sign z osize )) (PreH6 : ((Zabs (osize)) <= ocap)) (PreH7 : (same_sign old rsize )) (PreH8 : ((Zabs (rsize)) <= rcap)) (PreH9 : (rcap >= 0)) (PreH10 : (rop <> op)),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (old)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg retval (Zabs (rsize)) (Z.max (n) (rcap)) )
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
|--
  EX (rcap_2: Z) ,
  “ (z__mp_alloc = (Z.max (n) (rcap_2))) ”
  &&  “ (z__mp_alloc = (Z.max (n) (rcap_2))) ”
  &&  “ (n = (Zabs (osize))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= (Z.max (n) (rcap_2))) ”
  &&  “ (same_sign z osize ) ”
  &&  “ ((Zabs (osize)) <= ocap) ”
  &&  “ (same_sign old rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (rop <> op) ”
  &&  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (UIntArray.undef_full retval n )
  **  (UIntArray.undef_seg retval n (Z.max (n) (rcap_2)) )
).

Definition mpz_set_entail_wit_5_neq :=
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rsize: Z) (rcap: Z) (n: Z) (rop__mp_alloc: Z) (rop__mp_d: Z) (rp: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (z)) n )) (PreH2 : (n = (Zabs (osize)))) (PreH3 : (n >= 0)) (PreH4 : (n <= (Z.max (n) (rcap)))) (PreH5 : (same_sign z osize )) (PreH6 : ((Zabs (osize)) <= ocap)) (PreH7 : (same_sign old rsize )) (PreH8 : ((Zabs (rsize)) <= rcap)) (PreH9 : (rcap >= 0)) (PreH10 : (rop__mp_alloc = (Z.max (n) (rcap)))) (PreH11 : (rop__mp_d = rp)) (PreH12 : (rop <> op)),
  (mpd_store_Z UINT_MOD optr (Zabs (z)) n )
  **  (mpd_store_Z UINT_MOD rp (Zabs (z)) n )
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rop__mp_alloc)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rop__mp_d)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (UIntArray.undef_seg optr n ocap )
  **  (UIntArray.undef_seg rp n (Z.max (n) (rcap)) )
|--
  EX (optr_2: Z)  (osize_2: Z)  (ocap_2: Z)  (rsize_2: Z)  (rcap_2: Z)  (rop__mp_alloc_2: Z)  (rop__mp_d_2: Z) ,
  “ (n = (Zabs (osize_2))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= (Z.max (n) (rcap_2))) ”
  &&  “ (same_sign z osize_2 ) ”
  &&  “ ((Zabs (osize_2)) <= ocap_2) ”
  &&  “ (same_sign old rsize_2 ) ”
  &&  “ ((Zabs (rsize_2)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (rop__mp_alloc_2 = (Z.max (n) (rcap_2))) ”
  &&  “ (rop__mp_d_2 = rp) ”
  &&  “ (rop <> op) ”
  &&  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize_2)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rop__mp_alloc_2)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rop__mp_d_2)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr_2)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize_2)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap_2)
  **  (mpd_store_Z_compact UINT_MOD optr_2 (Zabs (z)) n )
  **  (UIntArray.undef_seg optr_2 n ocap_2 )
  **  (mpd_store_Z UINT_MOD rp (Zabs (z)) n )
  **  (UIntArray.undef_seg rp n (Z.max (n) (rcap_2)) )
) \/
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rsize: Z) (rcap: Z) (n: Z) (rop__mp_alloc: Z) (rop__mp_d: Z) (rp: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (z)) n )) (PreH2 : (n = (Zabs (osize)))) (PreH3 : (n >= 0)) (PreH4 : (n <= (Z.max (n) (rcap)))) (PreH5 : (same_sign z osize )) (PreH6 : ((Zabs (osize)) <= ocap)) (PreH7 : (same_sign old rsize )) (PreH8 : ((Zabs (rsize)) <= rcap)) (PreH9 : (rcap >= 0)) (PreH10 : (rop__mp_alloc = (Z.max (n) (rcap)))) (PreH11 : (rop__mp_d = rp)) (PreH12 : (rop <> op)),
  (mpd_store_Z UINT_MOD optr (Zabs (z)) n )
  **  (mpd_store_Z UINT_MOD rp (Zabs (z)) n )
  **  (UIntArray.undef_seg rp n (Z.max (n) (rcap)) )
|--
  EX (rcap_2: Z) ,
  “ (rop__mp_d = rp) ”
  &&  “ (rop__mp_alloc = (Z.max (n) (rcap_2))) ”
  &&  “ (rop__mp_d = rp) ”
  &&  “ (rop__mp_alloc = (Z.max (n) (rcap_2))) ”
  &&  “ (n = (Zabs (osize))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= (Z.max (n) (rcap_2))) ”
  &&  “ (same_sign z osize ) ”
  &&  “ ((Zabs (osize)) <= ocap) ”
  &&  “ (same_sign old rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap_2) ”
  &&  “ (rcap_2 >= 0) ”
  &&  “ (rop <> op) ”
  &&  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (mpd_store_Z UINT_MOD rp (Zabs (z)) n )
  **  (UIntArray.undef_seg rp n (Z.max (n) (rcap_2)) )
).

Definition mpz_set_return_wit_1_neq :=
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rsize: Z) (rcap: Z) (n: Z) (rop__mp_alloc: Z) (rop__mp_d: Z) (rp: Z)  (PreH1 : (n = (Zabs (osize)))) (PreH2 : (n >= 0)) (PreH3 : (n <= (Z.max (n) (rcap)))) (PreH4 : (same_sign z osize )) (PreH5 : ((Zabs (osize)) <= ocap)) (PreH6 : (same_sign old rsize )) (PreH7 : ((Zabs (rsize)) <= rcap)) (PreH8 : (rcap >= 0)) (PreH9 : (rop__mp_alloc = (Z.max (n) (rcap)))) (PreH10 : (rop__mp_d = rp)) (PreH11 : (rop <> op)),
  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rop__mp_alloc)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rop__mp_d)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (UIntArray.undef_seg optr n ocap )
  **  (mpd_store_Z UINT_MOD rp (Zabs (z)) n )
  **  (UIntArray.undef_seg rp n (Z.max (n) (rcap)) )
|--
  (store_Z rop z )
  **  (store_Z op z )
) \/
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rsize: Z) (rcap: Z) (n: Z) (rop__mp_alloc: Z) (rop__mp_d: Z) (rp: Z)  (PreH1 : (n = (Zabs (osize)))) (PreH2 : (n >= 0)) (PreH3 : (n <= (Z.max (n) (rcap)))) (PreH4 : (same_sign z osize )) (PreH5 : ((Zabs (osize)) <= ocap)) (PreH6 : (same_sign old rsize )) (PreH7 : ((Zabs (rsize)) <= rcap)) (PreH8 : (rcap >= 0)) (PreH9 : (rop__mp_alloc = (Z.max (n) (rcap)))) (PreH10 : (rop__mp_d = rp)) (PreH11 : (rop <> op)),
  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (mpd_store_Z UINT_MOD rp (Zabs (z)) n )
  **  (UIntArray.undef_seg rp n (Z.max (n) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg rop__mp_d (Zabs (osize)) rop__mp_alloc )
  **  (mpd_store_Z_compact UINT_MOD rop__mp_d (Zabs (z)) (Zabs (osize)) )
).

Definition mpz_set_return_wit_1_neq_split_goal_spatial :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rsize: Z) (rcap: Z) (n: Z) (rop__mp_alloc: Z) (rop__mp_d: Z) (rp: Z)  (PreH1 : (n = (Zabs (osize)))) (PreH2 : (n >= 0)) (PreH3 : (n <= (Z.max (n) (rcap)))) (PreH4 : (same_sign z osize )) (PreH5 : ((Zabs (osize)) <= ocap)) (PreH6 : (same_sign old rsize )) (PreH7 : ((Zabs (rsize)) <= rcap)) (PreH8 : (rcap >= 0)) (PreH9 : (rop__mp_alloc = (Z.max (n) (rcap)))) (PreH10 : (rop__mp_d = rp)) (PreH11 : (rop <> op)),
  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (mpd_store_Z UINT_MOD rp (Zabs (z)) n )
  **  (UIntArray.undef_seg rp n (Z.max (n) (rcap)) )
|--
  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) (Zabs (osize)) )
  **  (UIntArray.undef_seg rop__mp_d (Zabs (osize)) rop__mp_alloc )
  **  (mpd_store_Z_compact UINT_MOD rop__mp_d (Zabs (z)) (Zabs (osize)) )
.

Definition mpz_set_return_wit_2_eq :=
forall (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)) (PreH2 : (rop = op)),
  (store_Z op z )
|--
  “ (rop = op) ”
  &&  (store_Z op z )
.

Definition mpz_set_return_wit_3_neq :=
(
forall (old: Z) (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)),
  (store_Z rop old )
  **  (store_Z op z )
|--
  (store_Z rop z )
  **  (store_Z op z )
) \/
(
forall (old: Z) (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)),
  (store_Z rop old )
  **  (store_Z op z )
|--
  (store_Z rop z )
  **  (store_Z op z )
).

Definition mpz_set_return_wit_3_neq_split_goal_spatial :=
forall (old: Z) (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop = op)),
  (store_Z rop old )
  **  (store_Z op z )
|--
  (store_Z rop z )
  **  (store_Z op z )
.

Definition mpz_set_partial_solve_wit_1_neq :=
forall (old: Z) (z: Z) (rop: Z) (op: Z)  (PreH1 : (rop <> op)),
  (store_Z rop old )
  **  (store_Z op z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (rop <> op) ”
  &&  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z rop old )
.

Definition mpz_set_partial_solve_wit_2_neq_pure :=
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign z size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (rop <> op)),
  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  (store_Z rop old )
|--
  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
) \/
(
forall (old: Z) (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign z size )) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (rop <> op)),
  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  (store_Z rop old )
|--
  “ (INT_MIN < size) ”
).

Definition mpz_set_partial_solve_wit_2_neq_pure_split_goal_1 :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign z size )) (PreH6 : ((Zabs (size)) <= cap)) (PreH7 : (rop <> op)),
  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  (store_Z rop old )
|--
  “ (INT_MIN < size) ”
.

Definition mpz_set_partial_solve_wit_2_neq_aux :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign z size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (rop <> op)),
  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z rop old )
|--
  “ (INT_MIN < size) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (rop <> op) ”
  &&  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z rop old )
.

Definition mpz_set_partial_solve_wit_2_neq := mpz_set_partial_solve_wit_2_neq_pure -> mpz_set_partial_solve_wit_2_neq_aux.

Definition mpz_set_partial_solve_wit_3_neq_pure :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (n: Z)  (PreH1 : (n = (Zabs (osize)))) (PreH2 : (n >= 0)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)) (PreH5 : (same_sign old rsize )) (PreH6 : ((Zabs (rsize)) <= rcap)) (PreH7 : (rcap >= 0)) (PreH8 : (rop <> op)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "rop" ) )) # Ptr  |-> rop)
  **  ((( &( "op" ) )) # Ptr  |-> op)
  **  ((( &( "rp" ) )) # Ptr  |->_)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (UIntArray.undef_seg optr n ocap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (old)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
|--
  “ (n <= INT_MAX) ”
  &&  “ (rcap <= INT_MAX) ”
.

Definition mpz_set_partial_solve_wit_3_neq_aux :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rptr: Z) (rsize: Z) (rcap: Z) (n: Z)  (PreH1 : (n = (Zabs (osize)))) (PreH2 : (n >= 0)) (PreH3 : (same_sign z osize )) (PreH4 : ((Zabs (osize)) <= ocap)) (PreH5 : (same_sign old rsize )) (PreH6 : ((Zabs (rsize)) <= rcap)) (PreH7 : (rcap >= 0)) (PreH8 : (rop <> op)),
  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (UIntArray.undef_seg optr n ocap )
  **  (mpd_store_Z_compact UINT_MOD rptr (Zabs (old)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
|--
  “ (rcap >= 0) ”
  &&  “ (rcap <= INT_MAX) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (same_sign old rsize ) ”
  &&  “ (n = (Zabs (osize))) ”
  &&  “ (n >= 0) ”
  &&  “ (same_sign z osize ) ”
  &&  “ ((Zabs (osize)) <= ocap) ”
  &&  “ (same_sign old rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (rop <> op) ”
  &&  (mpd_store_Z_compact UINT_MOD rptr (Zabs (old)) (Zabs (rsize)) )
  **  (UIntArray.undef_seg rptr (Zabs (rsize)) rcap )
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rcap)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rptr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (UIntArray.undef_seg optr n ocap )
.

Definition mpz_set_partial_solve_wit_3_neq := mpz_set_partial_solve_wit_3_neq_pure -> mpz_set_partial_solve_wit_3_neq_aux.

Definition mpz_set_partial_solve_wit_4_neq :=
forall (old: Z) (z: Z) (rop: Z) (op: Z) (optr: Z) (osize: Z) (ocap: Z) (rsize: Z) (rcap: Z) (n: Z) (rop__mp_alloc: Z) (rop__mp_d: Z) (rp: Z)  (PreH1 : (n = (Zabs (osize)))) (PreH2 : (n >= 0)) (PreH3 : (n <= (Z.max (n) (rcap)))) (PreH4 : (same_sign z osize )) (PreH5 : ((Zabs (osize)) <= ocap)) (PreH6 : (same_sign old rsize )) (PreH7 : ((Zabs (rsize)) <= rcap)) (PreH8 : (rcap >= 0)) (PreH9 : (rop__mp_alloc = (Z.max (n) (rcap)))) (PreH10 : (rop__mp_d = rp)) (PreH11 : (rop <> op)),
  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rop__mp_alloc)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rop__mp_d)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (mpd_store_Z_compact UINT_MOD optr (Zabs (z)) n )
  **  (UIntArray.undef_seg optr n ocap )
  **  (UIntArray.undef_full rp n )
  **  (UIntArray.undef_seg rp n (Z.max (n) (rcap)) )
|--
  “ (is_compact_Z UINT_MOD (Zabs (z)) n ) ”
  &&  “ (n = (Zabs (osize))) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= (Z.max (n) (rcap))) ”
  &&  “ (same_sign z osize ) ”
  &&  “ ((Zabs (osize)) <= ocap) ”
  &&  “ (same_sign old rsize ) ”
  &&  “ ((Zabs (rsize)) <= rcap) ”
  &&  “ (rcap >= 0) ”
  &&  “ (rop__mp_alloc = (Z.max (n) (rcap))) ”
  &&  “ (rop__mp_d = rp) ”
  &&  “ (rop <> op) ”
  &&  (mpd_store_Z UINT_MOD optr (Zabs (z)) n )
  **  (UIntArray.undef_full rp n )
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> rsize)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> rop__mp_alloc)
  **  ((&((rop)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rop__mp_d)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> optr)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> osize)
  **  ((&((op)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> ocap)
  **  (UIntArray.undef_seg optr n ocap )
  **  (UIntArray.undef_seg rp n (Z.max (n) (rcap)) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_set_safety_wit_1_eq : mpz_set_safety_wit_1_eq.
Axiom proof_of_mpz_set_entail_wit_1_eq : mpz_set_entail_wit_1_eq.
Axiom proof_of_mpz_set_entail_wit_2_neq : mpz_set_entail_wit_2_neq.
Axiom proof_of_mpz_set_entail_wit_3_neq : mpz_set_entail_wit_3_neq.
Axiom proof_of_mpz_set_entail_wit_4_neq : mpz_set_entail_wit_4_neq.
Axiom proof_of_mpz_set_entail_wit_5_neq : mpz_set_entail_wit_5_neq.
Axiom proof_of_mpz_set_return_wit_1_neq : mpz_set_return_wit_1_neq.
Axiom proof_of_mpz_set_return_wit_2_eq : mpz_set_return_wit_2_eq.
Axiom proof_of_mpz_set_return_wit_3_neq : mpz_set_return_wit_3_neq.
Axiom proof_of_mpz_set_partial_solve_wit_1_neq : mpz_set_partial_solve_wit_1_neq.
Axiom proof_of_mpz_set_partial_solve_wit_2_neq_pure : mpz_set_partial_solve_wit_2_neq_pure.
Axiom proof_of_mpz_set_partial_solve_wit_2_neq : mpz_set_partial_solve_wit_2_neq.
Axiom proof_of_mpz_set_partial_solve_wit_3_neq_pure : mpz_set_partial_solve_wit_3_neq_pure.
Axiom proof_of_mpz_set_partial_solve_wit_3_neq : mpz_set_partial_solve_wit_3_neq.
Axiom proof_of_mpz_set_partial_solve_wit_4_neq : mpz_set_partial_solve_wit_4_neq.

End VC_Correct.
