From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mrz_realloc_if.
Definition raw : naive_C_Rules.Spec ([ * struct "__mpz_struct"; i32],  * u32)%ctype :=
  fun F =>
ALL (ptr: Z),
ALL (sz: Z),
ALL (cap: Z),
HoareFun ([ * struct "__mpz_struct"; i32],  * u32)%ctype
  (fun '((_ as z), (_ as n)) =>
  (“ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (n) (cap))) ”
  &&  (UIntArray.undef_full ptr cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun '((_ as z), (_ as n)) retval =>
  (EX (z__mp_alloc: Z) ,
  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (UIntArray.undef_full retval (Z.max (n) (cap)) )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)))
  F.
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
Module mpz_realloc.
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
End mpz_realloc.
End Specs.

Module FnPtrSpec.
Module mrz_realloc_if.
Definition raw : Assertion :=
  func_ptr_spec ( &( "mrz_realloc_if" ) ) Specs.mrz_realloc_if.raw.
Definition preserving : Assertion :=
  func_ptr_spec ( &( "mrz_realloc_if" ) ) Specs.mrz_realloc_if.preserving.
End mrz_realloc_if.
Module mpz_realloc.
Definition preserving : Assertion :=
  func_ptr_spec ( &( "mpz_realloc" ) ) Specs.mpz_realloc.preserving.
Definition raw : Assertion :=
  func_ptr_spec ( &( "mpz_realloc" ) ) Specs.mpz_realloc.raw.
End mpz_realloc.
End FnPtrSpec.

(*----- Function mrz_realloc_if -----*)

Definition mrz_realloc_if_return_wit_1_preserving :=
(
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (z: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  EX (z__mp_alloc: Z) ,
  “ (same_sign m old ) ”
  &&  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) (Z.max (n) (cap)) )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
) \/
(
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (cap = (Z.max (n) (cap))) ”
  &&  “ (cap = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) (Z.max (n) (cap)) )
).

Definition mrz_realloc_if_return_wit_1_preserving_split_goal_1 :=
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (cap = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_1_preserving_split_goal_2 :=
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  “ (cap = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_1_preserving_split_goal_spatial :=
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
|--
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) (Z.max (n) (cap)) )
.

Definition mrz_realloc_if_return_wit_2_raw :=
(
forall (ptr: Z) (sz: Z) (cap: Z) (z: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full ptr cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  EX (z__mp_alloc: Z) ,
  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (UIntArray.undef_full ptr (Z.max (n) (cap)) )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
) \/
(
forall (ptr: Z) (sz: Z) (cap: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full ptr cap )
|--
  “ (cap = (Z.max (n) (cap))) ”
  &&  “ (cap = (Z.max (n) (cap))) ”
  &&  (UIntArray.undef_full ptr (Z.max (n) (cap)) )
).

Definition mrz_realloc_if_return_wit_2_raw_split_goal_1 :=
forall (ptr: Z) (sz: Z) (cap: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full ptr cap )
|--
  “ (cap = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_2_raw_split_goal_2 :=
forall (ptr: Z) (sz: Z) (cap: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full ptr cap )
|--
  “ (cap = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_2_raw_split_goal_spatial :=
forall (ptr: Z) (sz: Z) (cap: Z) (n: Z)  (PreH1 : (n <= cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full ptr cap )
|--
  (UIntArray.undef_full ptr (Z.max (n) (cap)) )
.

Definition mrz_realloc_if_return_wit_3_raw :=
(
forall (sz: Z) (cap: Z) (z: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (r__mp_alloc = (Z.max (n) (1)))) (PreH2 : (n > cap)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (n >= 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full retval (Z.max (n) (1)) )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)
|--
  EX (z__mp_alloc: Z) ,
  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (UIntArray.undef_full retval (Z.max (n) (cap)) )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)
) \/
(
forall (sz: Z) (cap: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (r__mp_alloc = (Z.max (n) (1)))) (PreH2 : (n > cap)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (n >= 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full retval (Z.max (n) (1)) )
|--
  “ (r__mp_alloc = (Z.max (n) (cap))) ”
  &&  “ (r__mp_alloc = (Z.max (n) (cap))) ”
  &&  (UIntArray.undef_full retval (Z.max (n) (cap)) )
).

Definition mrz_realloc_if_return_wit_3_raw_split_goal_1 :=
forall (sz: Z) (cap: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (r__mp_alloc = (Z.max (n) (1)))) (PreH2 : (n > cap)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (n >= 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full retval (Z.max (n) (1)) )
|--
  “ (r__mp_alloc = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_3_raw_split_goal_2 :=
forall (sz: Z) (cap: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (r__mp_alloc = (Z.max (n) (1)))) (PreH2 : (n > cap)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (n >= 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full retval (Z.max (n) (1)) )
|--
  “ (r__mp_alloc = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_3_raw_split_goal_spatial :=
forall (sz: Z) (cap: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (r__mp_alloc = (Z.max (n) (1)))) (PreH2 : (n > cap)) (PreH3 : (cap >= 0)) (PreH4 : (cap <= INT_MAX)) (PreH5 : (n >= 0)) (PreH6 : (n <= INT_MAX)) (PreH7 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full retval (Z.max (n) (1)) )
|--
  (UIntArray.undef_full retval (Z.max (n) (cap)) )
.

Definition mrz_realloc_if_return_wit_4_preserving :=
(
forall (old: Z) (cap: Z) (m: Z) (z: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> r__mp_alloc)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)
|--
  EX (z__mp_alloc: Z) ,
  “ (same_sign m old ) ”
  &&  “ (z__mp_alloc = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (cap)) )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)
) \/
(
forall (old: Z) (cap: Z) (m: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
|--
  “ (r__mp_alloc = (Z.max (n) (cap))) ”
  &&  “ (r__mp_alloc = (Z.max (n) (cap))) ”
  &&  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (cap)) )
).

Definition mrz_realloc_if_return_wit_4_preserving_split_goal_1 :=
forall (old: Z) (cap: Z) (m: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
|--
  “ (r__mp_alloc = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_4_preserving_split_goal_2 :=
forall (old: Z) (cap: Z) (m: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
|--
  “ (r__mp_alloc = (Z.max (n) (cap))) ”
.

Definition mrz_realloc_if_return_wit_4_preserving_split_goal_spatial :=
forall (old: Z) (cap: Z) (m: Z) (n: Z) (retval: Z) (r__mp_alloc: Z)  (PreH1 : (same_sign m old )) (PreH2 : (r__mp_alloc = (Z.max (n) (1)))) (PreH3 : (n > cap)) (PreH4 : (cap >= 0)) (PreH5 : (cap <= INT_MAX)) (PreH6 : (n >= 0)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Zabs (old)) <= cap)) (PreH9 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (1)) )
|--
  (mpd_store_Z_compact UINT_MOD retval (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg retval (Zabs (old)) (Z.max (n) (cap)) )
.

Definition mrz_realloc_if_partial_solve_wit_1_raw_pure :=
(
forall (ptr: Z) (sz: Z) (cap: Z) (z: Z) (n: Z)  (PreH1 : (n > cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ ((Zabs (sz)) <= (Z.max (n) (1))) ”
) \/
(
forall (ptr: Z) (sz: Z) (cap: Z) (z: Z) (n: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (cap >= INT_MIN)) (PreH3 : (sz >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (n > cap)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ ((Zabs (sz)) <= (Z.max (n) (1))) ”
).

Definition mrz_realloc_if_partial_solve_wit_1_raw_pure_split_goal_1 :=
forall (ptr: Z) (sz: Z) (cap: Z) (z: Z) (n: Z)  (PreH1 : (sz <= INT_MAX)) (PreH2 : (cap >= INT_MIN)) (PreH3 : (sz >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (n > cap)) (PreH6 : (cap >= 0)) (PreH7 : (cap <= INT_MAX)) (PreH8 : (n >= 0)) (PreH9 : (n <= INT_MAX)) (PreH10 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  ((( &( "z" ) )) # Ptr  |-> z)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (UIntArray.undef_full ptr cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ ((Zabs (sz)) <= (Z.max (n) (1))) ”
.

Definition mrz_realloc_if_partial_solve_wit_1_raw_aux :=
forall (ptr: Z) (sz: Z) (cap: Z) (z: Z) (n: Z)  (PreH1 : (n > cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (sz)) <= (Z.max (n) (cap)))),
  (UIntArray.undef_full ptr cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (n >= cap) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (n) (1))) ”
  &&  “ (n > cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((Zabs (sz)) <= (Z.max (n) (cap))) ”
  &&  (UIntArray.undef_full ptr cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> sz)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mrz_realloc_if_partial_solve_wit_1_raw := mrz_realloc_if_partial_solve_wit_1_raw_pure -> mrz_realloc_if_partial_solve_wit_1_raw_aux.

Definition mrz_realloc_if_partial_solve_wit_2_preserving :=
forall (ptr: Z) (old: Z) (cap: Z) (m: Z) (z: Z) (n: Z)  (PreH1 : (n > cap)) (PreH2 : (cap >= 0)) (PreH3 : (cap <= INT_MAX)) (PreH4 : (n >= 0)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Zabs (old)) <= cap)) (PreH7 : (same_sign m old )),
  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
|--
  “ (n >= cap) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign m old ) ”
  &&  “ (n > cap) ”
  &&  “ (cap >= 0) ”
  &&  “ (cap <= INT_MAX) ”
  &&  “ (n >= 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ ((Zabs (old)) <= cap) ”
  &&  “ (same_sign m old ) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (m)) (Zabs (old)) )
  **  (UIntArray.undef_seg ptr (Zabs (old)) cap )
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> old)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((z)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mrz_realloc_if_return_wit_1_preserving : mrz_realloc_if_return_wit_1_preserving.
Axiom proof_of_mrz_realloc_if_return_wit_2_raw : mrz_realloc_if_return_wit_2_raw.
Axiom proof_of_mrz_realloc_if_return_wit_3_raw : mrz_realloc_if_return_wit_3_raw.
Axiom proof_of_mrz_realloc_if_return_wit_4_preserving : mrz_realloc_if_return_wit_4_preserving.
Axiom proof_of_mrz_realloc_if_partial_solve_wit_1_raw_pure : mrz_realloc_if_partial_solve_wit_1_raw_pure.
Axiom proof_of_mrz_realloc_if_partial_solve_wit_1_raw : mrz_realloc_if_partial_solve_wit_1_raw.
Axiom proof_of_mrz_realloc_if_partial_solve_wit_2_preserving : mrz_realloc_if_partial_solve_wit_2_preserving.

End VC_Correct.
