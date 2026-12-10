From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_realloc.
Definition raw : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
  fun F =>
ALL (ptr: Z),
ALL (sz: Z),
ALL (cap: Z),
HoareFun ([ * struct "__mpz_struct"; i32],  * u32)%ctype
  (fun '((_ as r), (_ as size)) =>
  (“ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (size) (1))) ”
  &&  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun '((_ as r), (_ as size)) retval =>
  (EX (r__mp_alloc: Z) ,
  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (UIntArray.undef_full retval (Z.max (size) (1)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)))
  F.
Definition preserving : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
  fun F =>
ALL (ptr: Z),
ALL (old: Z),
ALL (cap: Z),
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"; i32],  * u32)%ctype
  (fun '((_ as r), (_ as size)) =>
  (“ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun '((_ as r), (_ as size)) retval =>
  (EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (size) (1)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)))
  F.
End mpz_realloc.
Module gmp_realloc_limbs.
Definition default : naive_C_Rules.Spec ([ * u32; i32; i32],  * u32)%ctype :=
  fun F =>
ALL (len: Z),
ALL (n: Z),
HoareFun ([ * u32; i32; i32],  * u32)%ctype
  (fun '((_ as old), ((_ as old_size), (_ as size))) =>
  (“ (old_size >= 0) ”
  &&  “ (size >= old_size) ”
  &&  (mpd_store_Z_compact UINT_MOD old n len )
  **  (UIntArray.undef_seg old len old_size )))
  (fun '((_ as old), ((_ as old_size), (_ as size))) retval =>
  ((mpd_store_Z_compact UINT_MOD retval n len )
  **  (UIntArray.undef_seg retval len size )))
  F.
End gmp_realloc_limbs.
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
Module gmp_max.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (TT && emp ))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (Z.max (a) (b))) ”
  &&  emp))
  F.
End gmp_max.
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
Module mpz_realloc.
Definition raw : Assertion :=
  func_ptr_spec ( &( "mpz_realloc" ) ) Specs.mpz_realloc.raw.
Definition preserving : Assertion :=
  func_ptr_spec ( &( "mpz_realloc" ) ) Specs.mpz_realloc.preserving.
End mpz_realloc.
Module gmp_realloc_limbs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_realloc_limbs" ) ) Specs.gmp_realloc_limbs.default.
End gmp_realloc_limbs.
Module gmp_alloc_limbs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_alloc_limbs" ) ) Specs.gmp_alloc_limbs.default.
End gmp_alloc_limbs.
Module gmp_max.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_max" ) ) Specs.gmp_max.default.
End gmp_max.
Module gmp_abs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End gmp_abs.
End FnPtrSpec.

(*----- Function mpz_realloc -----*)

Definition mpz_realloc_safety_wit_1_preserving :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z)  (PreH1 : (size >= cap)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (old)) <= cap)) (PreH6 : (same_sign n old )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_realloc_safety_wit_2_raw :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z)  (PreH1 : (size >= cap)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (sz)) <= (Z.max (size) (1)))),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_realloc_safety_wit_3_raw :=
forall (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (sz)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH9 : (cap <> 0)),
  ((( &( "size" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.undef_full retval_2 retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ False ”
.

Definition mpz_realloc_safety_wit_4_raw :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (sz)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH9 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ False ”
.

Definition mpz_realloc_safety_wit_5_preserving :=
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_realloc_safety_wit_6_preserving :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_realloc_return_wit_1_preserving :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
).

Definition mpz_realloc_return_wit_1_preserving_split_goal_spatial :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
.

Definition mpz_realloc_return_wit_2_raw :=
(
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (sz)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH9 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (r__mp_alloc: Z) ,
  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (UIntArray.undef_full retval_2 (Z.max (size) (1)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
) \/
(
forall (ptr: Z) (sz: Z) (cap: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (sz)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH9 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (UIntArray.undef_full ptr cap )
|--
  (UIntArray.undef_full retval_2 (Z.max (size) (1)) )
).

Definition mpz_realloc_return_wit_2_raw_split_goal_spatial :=
forall (ptr: Z) (sz: Z) (cap: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (sz)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH9 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (UIntArray.undef_full ptr cap )
|--
  (UIntArray.undef_full retval_2 (Z.max (size) (1)) )
.

Definition mpz_realloc_return_wit_3_raw :=
(
forall (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (sz)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH9 : (cap <> 0)),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.undef_full retval_2 retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  EX (r__mp_alloc: Z) ,
  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (UIntArray.undef_full retval_2 (Z.max (size) (1)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
) \/
(
forall (sz: Z) (cap: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (sz)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH9 : (cap <> 0)),
  (UIntArray.undef_full retval_2 retval )
|--
  (UIntArray.undef_full retval_2 (Z.max (size) (1)) )
).

Definition mpz_realloc_return_wit_3_raw_split_goal_spatial :=
forall (sz: Z) (cap: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (sz)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH9 : (cap <> 0)),
  (UIntArray.undef_full retval_2 retval )
|--
  (UIntArray.undef_full retval_2 (Z.max (size) (1)) )
.

Definition mpz_realloc_return_wit_4_preserving :=
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <= retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
.

Definition mpz_realloc_return_wit_5_preserving :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (0 = old) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
).

Definition mpz_realloc_return_wit_5_preserving_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (0 = old) ”
.

Definition mpz_realloc_return_wit_5_preserving_split_goal_spatial :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
.

Definition mpz_realloc_return_wit_6_preserving :=
(
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 > retval)) (PreH2 : (retval_3 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 0)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  EX (r__mp_alloc: Z) ,
  “ (same_sign n old ) ”
  &&  “ (r__mp_alloc = (Z.max (size) (1))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) (Z.max (size) (1)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
) \/
(
forall (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  TT && emp 
|--
  “ (0 = old) ”
  &&  emp
).

Definition mpz_realloc_return_wit_6_preserving_split_goal_1 :=
forall (old: Z) (cap: Z) (n: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 = (Zabs (old)))) (PreH3 : (retval = (Z.max (size) (1)))) (PreH4 : (size >= cap)) (PreH5 : (size <= INT_MAX)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign n old )) (PreH10 : (cap <> 0)),
  (0 = old)
.

Definition mpz_realloc_partial_solve_wit_1_preserving :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z)  (PreH1 : (size >= cap)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (old)) <= cap)) (PreH6 : (same_sign n old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_realloc_partial_solve_wit_2_raw :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z)  (PreH1 : (size >= cap)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : ((Zabs (sz)) <= (Z.max (size) (1)))),
  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (size) (1))) ”
  &&  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_realloc_partial_solve_wit_3_raw :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap <> 0)),
  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (size) (1))) ”
  &&  “ (cap <> 0) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
.

Definition mpz_realloc_partial_solve_wit_4_preserving_pure :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= cap) ”
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (old >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (old)) <= cap)) (PreH12 : (same_sign n old )) (PreH13 : (cap <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= cap) ”
).

Definition mpz_realloc_partial_solve_wit_4_preserving_pure_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (old >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (old)) <= cap)) (PreH12 : (same_sign n old )) (PreH13 : (cap <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= cap) ”
.

Definition mpz_realloc_partial_solve_wit_4_preserving_aux :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (cap >= 0) ”
  &&  “ (retval >= cap) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  “ (cap <> 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_realloc_partial_solve_wit_4_preserving := mpz_realloc_partial_solve_wit_4_preserving_pure -> mpz_realloc_partial_solve_wit_4_preserving_aux.

Definition mpz_realloc_partial_solve_wit_5_raw_pure :=
(
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr 0 cap )
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ (retval >= cap) ”
) \/
(
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (sz >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (cap >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH12 : (cap <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr 0 cap )
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ (retval >= cap) ”
).

Definition mpz_realloc_partial_solve_wit_5_raw_pure_split_goal_1 :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (sz >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (cap >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH12 : (cap <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr 0 cap )
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ (retval >= cap) ”
.

Definition mpz_realloc_partial_solve_wit_5_raw_aux :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap <> 0)),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr 0 cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ (cap >= 0) ”
  &&  “ (retval >= cap) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (size) (1))) ”
  &&  “ (cap <> 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr 0 0 )
  **  (UIntArray.undef_seg ptr 0 cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
.

Definition mpz_realloc_partial_solve_wit_5_raw := mpz_realloc_partial_solve_wit_5_raw_pure -> mpz_realloc_partial_solve_wit_5_raw_aux.

Definition mpz_realloc_partial_solve_wit_6_raw :=
forall (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 0 0 )
  **  (UIntArray.undef_seg retval_2 0 retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (size) (1))) ”
  &&  “ (cap <> 0) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (mpd_store_Z_compact UINT_MOD retval_2 0 0 )
  **  (UIntArray.undef_seg retval_2 0 retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
.

Definition mpz_realloc_partial_solve_wit_7_raw_pure :=
(
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap = 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
) \/
(
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (sz >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH12 : (cap = 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
).

Definition mpz_realloc_partial_solve_wit_7_raw_pure_split_goal_1 :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (sz >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH12 : (cap = 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
.

Definition mpz_realloc_partial_solve_wit_7_raw_aux :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap = 0)),
  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (size) (1))) ”
  &&  “ (cap = 0) ”
  &&  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_realloc_partial_solve_wit_7_raw := mpz_realloc_partial_solve_wit_7_raw_pure -> mpz_realloc_partial_solve_wit_7_raw_aux.

Definition mpz_realloc_partial_solve_wit_8_preserving_pure :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap = 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (old >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (old)) <= cap)) (PreH12 : (same_sign n old )) (PreH13 : (cap = 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
).

Definition mpz_realloc_partial_solve_wit_8_preserving_pure_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (old >= INT_MIN)) (PreH5 : (retval >= INT_MIN)) (PreH6 : (retval = (Z.max (size) (1)))) (PreH7 : (size >= cap)) (PreH8 : (size <= INT_MAX)) (PreH9 : (cap >= 0)) (PreH10 : (cap <= INT_MAX)) (PreH11 : ((Zabs (old)) <= cap)) (PreH12 : (same_sign n old )) (PreH13 : (cap = 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
.

Definition mpz_realloc_partial_solve_wit_8_preserving_aux :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap = 0)),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (retval >= 0) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  “ (cap = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_realloc_partial_solve_wit_8_preserving := mpz_realloc_partial_solve_wit_8_preserving_pure -> mpz_realloc_partial_solve_wit_8_preserving_aux.

Definition mpz_realloc_partial_solve_wit_9_preserving_pure :=
(
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (old <= INT_MAX) ”
  &&  “ (INT_MIN < old) ”
) \/
(
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (old)) <= cap)) (PreH11 : (same_sign n old )) (PreH12 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
).

Definition mpz_realloc_partial_solve_wit_9_preserving_pure_split_goal_1 :=
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (old)) <= cap)) (PreH11 : (same_sign n old )) (PreH12 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
.

Definition mpz_realloc_partial_solve_wit_9_preserving_aux :=
forall (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap <> 0)),
  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
  &&  “ (old <= INT_MAX) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  “ (cap <> 0) ”
  &&  (mpd_store_Z_compact UINT_MOD retval_2 (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval_2 (Zabs (old)) retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
.

Definition mpz_realloc_partial_solve_wit_9_preserving := mpz_realloc_partial_solve_wit_9_preserving_pure -> mpz_realloc_partial_solve_wit_9_preserving_aux.

Definition mpz_realloc_partial_solve_wit_10_raw_pure :=
(
forall (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap <> 0)),
  ((( &( "size" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.undef_full retval_2 retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ (sz <= INT_MAX) ”
  &&  “ (INT_MIN < sz) ”
) \/
(
forall (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (sz >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH11 : (cap <> 0)),
  ((( &( "size" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.undef_full retval_2 retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ (INT_MIN < sz) ”
).

Definition mpz_realloc_partial_solve_wit_10_raw_pure_split_goal_1 :=
forall (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (sz >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH11 : (cap <> 0)),
  ((( &( "size" ) )) # Int  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.undef_full retval_2 retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ (INT_MIN < sz) ”
.

Definition mpz_realloc_partial_solve_wit_10_raw_aux :=
forall (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap <> 0)),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.undef_full retval_2 retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
|--
  “ (INT_MIN < sz) ”
  &&  “ (sz <= INT_MAX) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (size) (1))) ”
  &&  “ (cap <> 0) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
  **  (UIntArray.undef_full retval_2 retval )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
.

Definition mpz_realloc_partial_solve_wit_10_raw := mpz_realloc_partial_solve_wit_10_raw_pure -> mpz_realloc_partial_solve_wit_10_raw_aux.

Definition mpz_realloc_partial_solve_wit_11_raw_pure :=
(
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (sz <= INT_MAX) ”
  &&  “ (INT_MIN < sz) ”
) \/
(
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (sz >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH11 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < sz) ”
).

Definition mpz_realloc_partial_solve_wit_11_raw_pure_split_goal_1 :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (sz >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH11 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < sz) ”
.

Definition mpz_realloc_partial_solve_wit_11_raw_aux :=
forall (ptr: Z) (sz: Z) (cap: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (size) (1)))) (PreH7 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < sz) ”
  &&  “ (sz <= INT_MAX) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (size) (1))) ”
  &&  “ (cap = 0) ”
  &&  (UIntArray.undef_full retval_2 retval )
  **  (UIntArray.undef_full ptr cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
.

Definition mpz_realloc_partial_solve_wit_11_raw := mpz_realloc_partial_solve_wit_11_raw_pure -> mpz_realloc_partial_solve_wit_11_raw_aux.

Definition mpz_realloc_partial_solve_wit_12_preserving_pure :=
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (old <= INT_MAX) ”
  &&  “ (INT_MIN < old) ”
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (old)) <= cap)) (PreH11 : (same_sign n old )) (PreH12 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
).

Definition mpz_realloc_partial_solve_wit_12_preserving_pure_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (old <= INT_MAX)) (PreH2 : (retval <= INT_MAX)) (PreH3 : (old >= INT_MIN)) (PreH4 : (retval >= INT_MIN)) (PreH5 : (retval = (Z.max (size) (1)))) (PreH6 : (size >= cap)) (PreH7 : (size <= INT_MAX)) (PreH8 : (cap >= 0)) (PreH9 : (cap <= INT_MAX)) (PreH10 : ((Zabs (old)) <= cap)) (PreH11 : (same_sign n old )) (PreH12 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "size" ) )) # Int  |-> retval)
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
.

Definition mpz_realloc_partial_solve_wit_12_preserving_aux :=
forall (ptr: Z) (old: Z) (cap: Z) (n: Z) (r: Z) (size: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (Z.max (size) (1)))) (PreH2 : (size >= cap)) (PreH3 : (size <= INT_MAX)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign n old )) (PreH8 : (cap = 0)),
  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
|--
  “ (INT_MIN < old) ”
  &&  “ (old <= INT_MAX) ”
  &&  “ (retval = (Z.max (size) (1))) ”
  &&  “ (size >= cap) ”
  &&  “ (size <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign n old ) ”
  &&  “ (cap = 0) ”
  &&  (UIntArray.undef_full retval_2 retval )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> retval)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval_2)
.

Definition mpz_realloc_partial_solve_wit_12_preserving := mpz_realloc_partial_solve_wit_12_preserving_pure -> mpz_realloc_partial_solve_wit_12_preserving_aux.

Definition mpz_realloc_which_implies_wit_1 :=
(
forall (r: Z) (r__mp_alloc: Z) (r__mp_d: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_full r__mp_d r__mp_alloc )
|--
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (mpd_store_Z_compact UINT_MOD r__mp_d 0 0 )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  (UIntArray.undef_seg r__mp_d 0 r__mp_alloc )
) \/
(
forall (r__mp_d: Z) ,
  TT && emp 
|--
  (mpd_store_Z_compact UINT_MOD r__mp_d 0 0 )
).

Definition mpz_realloc_which_implies_wit_1_split_goal_spatial :=
forall (r__mp_d: Z) ,
  TT && emp 
|--
  (mpd_store_Z_compact UINT_MOD r__mp_d 0 0 )
.

Definition mpz_realloc_which_implies_wit_2 :=
(
forall (r: Z) (r__mp_d: Z) (size: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (mpd_store_Z_compact UINT_MOD r__mp_d 0 0 )
  **  (UIntArray.undef_seg r__mp_d 0 size )
|--
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> r__mp_d)
  **  (UIntArray.undef_full r__mp_d size )
) \/
(
forall (r__mp_d: Z) (size: Z) ,
  (mpd_store_Z_compact UINT_MOD r__mp_d 0 0 )
  **  (UIntArray.undef_seg r__mp_d 0 size )
|--
  (UIntArray.undef_full r__mp_d size )
).

Definition mpz_realloc_which_implies_wit_2_split_goal_spatial :=
forall (r__mp_d: Z) (size: Z) ,
  (mpd_store_Z_compact UINT_MOD r__mp_d 0 0 )
  **  (UIntArray.undef_seg r__mp_d 0 size )
|--
  (UIntArray.undef_full r__mp_d size )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_realloc_safety_wit_1_preserving : mpz_realloc_safety_wit_1_preserving.
Axiom proof_of_mpz_realloc_safety_wit_2_raw : mpz_realloc_safety_wit_2_raw.
Axiom proof_of_mpz_realloc_safety_wit_3_raw : mpz_realloc_safety_wit_3_raw.
Axiom proof_of_mpz_realloc_safety_wit_4_raw : mpz_realloc_safety_wit_4_raw.
Axiom proof_of_mpz_realloc_safety_wit_5_preserving : mpz_realloc_safety_wit_5_preserving.
Axiom proof_of_mpz_realloc_safety_wit_6_preserving : mpz_realloc_safety_wit_6_preserving.
Axiom proof_of_mpz_realloc_return_wit_1_preserving : mpz_realloc_return_wit_1_preserving.
Axiom proof_of_mpz_realloc_return_wit_2_raw : mpz_realloc_return_wit_2_raw.
Axiom proof_of_mpz_realloc_return_wit_3_raw : mpz_realloc_return_wit_3_raw.
Axiom proof_of_mpz_realloc_return_wit_4_preserving : mpz_realloc_return_wit_4_preserving.
Axiom proof_of_mpz_realloc_return_wit_5_preserving : mpz_realloc_return_wit_5_preserving.
Axiom proof_of_mpz_realloc_return_wit_6_preserving : mpz_realloc_return_wit_6_preserving.
Axiom proof_of_mpz_realloc_partial_solve_wit_1_preserving : mpz_realloc_partial_solve_wit_1_preserving.
Axiom proof_of_mpz_realloc_partial_solve_wit_2_raw : mpz_realloc_partial_solve_wit_2_raw.
Axiom proof_of_mpz_realloc_partial_solve_wit_3_raw : mpz_realloc_partial_solve_wit_3_raw.
Axiom proof_of_mpz_realloc_partial_solve_wit_4_preserving_pure : mpz_realloc_partial_solve_wit_4_preserving_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_4_preserving : mpz_realloc_partial_solve_wit_4_preserving.
Axiom proof_of_mpz_realloc_partial_solve_wit_5_raw_pure : mpz_realloc_partial_solve_wit_5_raw_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_5_raw : mpz_realloc_partial_solve_wit_5_raw.
Axiom proof_of_mpz_realloc_partial_solve_wit_6_raw : mpz_realloc_partial_solve_wit_6_raw.
Axiom proof_of_mpz_realloc_partial_solve_wit_7_raw_pure : mpz_realloc_partial_solve_wit_7_raw_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_7_raw : mpz_realloc_partial_solve_wit_7_raw.
Axiom proof_of_mpz_realloc_partial_solve_wit_8_preserving_pure : mpz_realloc_partial_solve_wit_8_preserving_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_8_preserving : mpz_realloc_partial_solve_wit_8_preserving.
Axiom proof_of_mpz_realloc_partial_solve_wit_9_preserving_pure : mpz_realloc_partial_solve_wit_9_preserving_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_9_preserving : mpz_realloc_partial_solve_wit_9_preserving.
Axiom proof_of_mpz_realloc_partial_solve_wit_10_raw_pure : mpz_realloc_partial_solve_wit_10_raw_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_10_raw : mpz_realloc_partial_solve_wit_10_raw.
Axiom proof_of_mpz_realloc_partial_solve_wit_11_raw_pure : mpz_realloc_partial_solve_wit_11_raw_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_11_raw : mpz_realloc_partial_solve_wit_11_raw.
Axiom proof_of_mpz_realloc_partial_solve_wit_12_preserving_pure : mpz_realloc_partial_solve_wit_12_preserving_pure.
Axiom proof_of_mpz_realloc_partial_solve_wit_12_preserving : mpz_realloc_partial_solve_wit_12_preserving.
Axiom proof_of_mpz_realloc_which_implies_wit_1 : mpz_realloc_which_implies_wit_1.
Axiom proof_of_mpz_realloc_which_implies_wit_2 : mpz_realloc_which_implies_wit_2.

End VC_Correct.
