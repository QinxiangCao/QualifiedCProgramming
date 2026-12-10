From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.minigmp.GmpAux SimpleC.EE.Applications_human.minigmp.GmpNumber.
Import Aux.
Require Import SimpleC.EE.Applications_human.minigmp.mpz_neg_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.minigmp Require Import gmp_strategy_proof.

Module Specs.
Module mpz_neg.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u (-m) )
  **  (store_Z v m )))
  F.
Definition exported : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u (-m) )
  **  (store_Z v m )))
  F.
End mpz_neg.
Module mpn_copyi.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32], void)%ctype :=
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
Module gmp_free_limbs.
Definition default : naive_C_Rules.Spec ([ * u32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (len: Z),
HoareFun ([ * u32; i32], void)%ctype
  (fun '((_ as old), (_ as size)) =>
  ((mpd_store_Z_compact UINT_MOD old n len )
  **  (UIntArray.undef_seg old len size )))
  (fun '((_ as old), (_ as size)) (_ : unit) =>
  (TT && emp ))
  F.
End gmp_free_limbs.
Module gmp_alloc_limbs.
Definition default : naive_C_Rules.Spec ([i32],  * u32)%ctype :=
  fun F =>
HoareFun ([i32],  * u32)%ctype
  (fun size =>
  (“ (size >= 0) ”
  &&  emp))
  (fun size retval =>
  ((UIntArray.undef_full retval size )))
  F.
End gmp_alloc_limbs.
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
Module mpz_neg.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_neg" ) ) Specs.mpz_neg.default.
Definition exported : Assertion :=
  func_ptr_spec ( &( "mpz_neg" ) ) Specs.mpz_neg.exported.
End mpz_neg.
Module mpn_copyi.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_copyi" ) ) Specs.mpn_copyi.default.
End mpn_copyi.
Module gmp_free_limbs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_free_limbs" ) ) Specs.gmp_free_limbs.default.
End gmp_free_limbs.
Module gmp_alloc_limbs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_alloc_limbs" ) ) Specs.gmp_alloc_limbs.default.
End gmp_alloc_limbs.
Module gmp_abs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End gmp_abs.
End FnPtrSpec.

(*----- Function mpz_neg -----*)

Definition mpz_neg_safety_wit_1 :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
  **  ((( &( "digits" ) )) # Ptr  |-> retval_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (size <> (INT_MIN)) ”
) \/
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
  **  ((( &( "digits" ) )) # Ptr  |-> retval_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (size <> (INT_MIN)) ”
).

Definition mpz_neg_safety_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
  **  ((( &( "digits" ) )) # Ptr  |-> retval_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (size <> (INT_MIN)) ”
.

Definition mpz_neg_return_wit_1 :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> (-size))
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  (store_Z u (-m) )
  **  (store_Z v m )
) \/
(
forall (n: Z) (m: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
|--
  “ ((Zabs ((-size))) <= retval) ”
  &&  “ (same_sign (-m) (-size) ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs ((-size))) retval )
  **  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs ((-m))) (Zabs ((-size))) )
).

Definition mpz_neg_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
|--
  “ ((Zabs ((-size))) <= retval) ”
.

Definition mpz_neg_return_wit_1_split_goal_2 :=
forall (n: Z) (m: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
|--
  “ (same_sign (-m) (-size) ) ”
.

Definition mpz_neg_return_wit_1_split_goal_spatial :=
forall (n: Z) (m: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) )) (PreH2 : (same_sign n size_2 )) (PreH3 : ((Zabs (size_2)) <= cap_2)) (PreH4 : (retval = (Zabs (size)))) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (mpd_store_Z UINT_MOD retval_2 (Zabs (m)) retval )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  (UIntArray.undef_seg retval_2 (Zabs ((-size))) retval )
  **  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs ((-m))) (Zabs ((-size))) )
.

Definition mpz_neg_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) ,
  (store_Z u n )
  **  (store_Z v m )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z u n )
.

Definition mpz_neg_partial_solve_wit_2_pure :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign m size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  (store_Z u n )
|--
  “ (size <= INT_MAX) ”
  &&  “ (INT_MIN < size) ”
) \/
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  (store_Z u n )
|--
  “ (INT_MIN < size) ”
).

Definition mpz_neg_partial_solve_wit_2_pure_split_goal_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (same_sign m size )) (PreH6 : ((Zabs (size)) <= cap)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  (store_Z u n )
|--
  “ (INT_MIN < size) ”
.

Definition mpz_neg_partial_solve_wit_2_aux :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign m size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z u n )
|--
  “ (INT_MIN < size) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z u n )
.

Definition mpz_neg_partial_solve_wit_2 := mpz_neg_partial_solve_wit_2_pure -> mpz_neg_partial_solve_wit_2_aux.

Definition mpz_neg_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (retval = (Zabs (size)))) (PreH2 : (same_sign m size )) (PreH3 : ((Zabs (size)) <= cap)),
  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (store_Z u n )
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (same_sign n size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (n)) (Zabs (size_2)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_neg_partial_solve_wit_4 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign n size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign m size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (n)) (Zabs (size_2)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (same_sign n size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs (n)) (Zabs (size_2)) )
  **  (UIntArray.undef_seg ptr_2 (Zabs (size_2)) cap_2 )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_neg_partial_solve_wit_5_pure :=
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign n size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign m size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((( &( "digits" ) )) # Ptr  |->_)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (retval >= 0) ”
) \/
(
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (size_2 <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (cap >= INT_MIN)) (PreH7 : (size >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (size_2 >= INT_MIN)) (PreH10 : (cap_2 >= INT_MIN)) (PreH11 : (same_sign n size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign m size )) (PreH15 : ((Zabs (size)) <= cap)),
  ((( &( "digits" ) )) # Ptr  |->_)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (retval >= 0) ”
).

Definition mpz_neg_partial_solve_wit_5_pure_split_goal_1 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (retval <= INT_MAX)) (PreH4 : (size_2 <= INT_MAX)) (PreH5 : (cap_2 <= INT_MAX)) (PreH6 : (cap >= INT_MIN)) (PreH7 : (size >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (size_2 >= INT_MIN)) (PreH10 : (cap_2 >= INT_MIN)) (PreH11 : (same_sign n size_2 )) (PreH12 : ((Zabs (size_2)) <= cap_2)) (PreH13 : (retval = (Zabs (size)))) (PreH14 : (same_sign m size )) (PreH15 : ((Zabs (size)) <= cap)),
  ((( &( "digits" ) )) # Ptr  |->_)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "u" ) )) # Ptr  |-> u)
  **  ((( &( "v" ) )) # Ptr  |-> v)
|--
  “ (retval >= 0) ”
.

Definition mpz_neg_partial_solve_wit_5_aux :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z)  (PreH1 : (same_sign n size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign m size )) (PreH5 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (retval >= 0) ”
  &&  “ (same_sign n size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_neg_partial_solve_wit_5 := mpz_neg_partial_solve_wit_5_pure -> mpz_neg_partial_solve_wit_5_aux.

Definition mpz_neg_partial_solve_wit_6 :=
forall (n: Z) (m: Z) (u: Z) (v: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z) (ptr_2: Z) (size_2: Z) (cap_2: Z) (retval_2: Z)  (PreH1 : (same_sign n size_2 )) (PreH2 : ((Zabs (size_2)) <= cap_2)) (PreH3 : (retval = (Zabs (size)))) (PreH4 : (same_sign m size )) (PreH5 : ((Zabs (size)) <= cap)),
  (UIntArray.undef_full retval_2 retval )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (size)) )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (is_compact_Z UINT_MOD (Zabs (m)) (Zabs (size)) ) ”
  &&  “ (same_sign n size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (retval = (Zabs (size))) ”
  &&  “ (same_sign m size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  (mpd_store_Z UINT_MOD ptr (Zabs (m)) retval )
  **  (UIntArray.undef_full retval_2 retval )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
.

(* Shallow FunAssertion specs for mpz_neg. *)
Definition mpz_neg_sig : FuncSig := ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype.

Definition mpz_neg_default : naive_C_Rules.Spec mpz_neg_sig :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u (-m) )
  **  (store_Z v m )))
  F.

Definition mpz_neg_exported : naive_C_Rules.Spec mpz_neg_sig :=
  fun F =>
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as u), (_ as v)) =>
  ((store_Z u n )
  **  (store_Z v m )))
  (fun '((_ as u), (_ as v)) (_ : unit) =>
  ((store_Z u (-m) )
  **  (store_Z v m )))
  F.

Definition mpz_neg_default_entail_exported :=
forall (n: Z) (m: Z) (u: Z) (v: Z) ,
  ((store_Z u n )
  **  (store_Z v m ))
|--
EX (n_2: Z) (m_2: Z) ,
  ((store_Z u n_2 )
  **  (store_Z v m_2 ))
  **
  (  ((store_Z u (-m_2) )
  **  (store_Z v m_2 ))
  -*
  ((store_Z u (-m) )
  **  (store_Z v m )))
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.

Axiom proof_of_mpz_neg_safety_wit_1 : mpz_neg_safety_wit_1.
Axiom proof_of_mpz_neg_return_wit_1 : mpz_neg_return_wit_1.
Axiom proof_of_mpz_neg_partial_solve_wit_1 : mpz_neg_partial_solve_wit_1.
Axiom proof_of_mpz_neg_partial_solve_wit_2_pure : mpz_neg_partial_solve_wit_2_pure.
Axiom proof_of_mpz_neg_partial_solve_wit_2 : mpz_neg_partial_solve_wit_2.
Axiom proof_of_mpz_neg_partial_solve_wit_3 : mpz_neg_partial_solve_wit_3.
Axiom proof_of_mpz_neg_partial_solve_wit_4 : mpz_neg_partial_solve_wit_4.
Axiom proof_of_mpz_neg_partial_solve_wit_5_pure : mpz_neg_partial_solve_wit_5_pure.
Axiom proof_of_mpz_neg_partial_solve_wit_5 : mpz_neg_partial_solve_wit_5.
Axiom proof_of_mpz_neg_partial_solve_wit_6 : mpz_neg_partial_solve_wit_6.
Axiom proof_of_mpz_neg_default_entail_exported : mpz_neg_default_entail_exported.

End VC_Correct.
