From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_set_ui.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; u32], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (x0: Z),
HoareFun ([ * struct "__mpz_struct"; u32], void)%ctype
  (fun '((_ as r), (_ as x)) =>
  (“ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  (store_Z r old )))
  (fun '((_ as r), (_ as x)) (_ : unit) =>
  ((store_Z r x0 )))
  F.
End mpz_set_ui.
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
End mrz_realloc_if.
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
Module mpz_set_ui.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_set_ui" ) ) Specs.mpz_set_ui.default.
End mpz_set_ui.
Module mrz_realloc_if.
Definition raw : Assertion :=
  func_ptr_spec ( &( "mrz_realloc_if" ) ) Specs.mrz_realloc_if.raw.
End mrz_realloc_if.
Module mpz_realloc.
Definition raw : Assertion :=
  func_ptr_spec ( &( "mpz_realloc" ) ) Specs.mpz_realloc.raw.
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
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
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
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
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
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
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
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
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
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  EX (ptr_2: Z)  (size_2: Z)  (cap_2: Z) ,
  “ (x > 0) ”
  &&  “ (x = x0) ”
  &&  “ (same_sign old size_2 ) ”
  &&  “ ((Zabs (size_2)) <= cap_2) ”
  &&  “ (cap_2 >= 0) ”
  &&  “ (cap_2 <= INT_MAX) ”
  &&  “ ((Zabs (1)) <= (Z.max (1) (cap_2))) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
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
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> z__mp_alloc)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)
|--
  EX (cap_new: Z) ,
  “ (cap_new = (Z.max (1) (cap))) ”
  &&  “ (x > 0) ”
  &&  “ (x = x0) ”
  &&  “ (cap_new >= 1) ”
  &&  “ (cap_new <= INT_MAX) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> retval)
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
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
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
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 0)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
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
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_set_ui_partial_solve_wit_2 :=
forall (old: Z) (x0: Z) (r: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (x > 0)) (PreH2 : (x = x0)) (PreH3 : (same_sign old size )) (PreH4 : ((Zabs (size)) <= cap)) (PreH5 : (cap >= 0)) (PreH6 : (cap <= INT_MAX)) (PreH7 : ((Zabs (1)) <= (Z.max (1) (cap)))),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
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
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
.

Definition mpz_set_ui_partial_solve_wit_3 :=
forall (x0: Z) (r: Z) (x: Z) (cap: Z) (cap_new: Z) (rp_p_v: Z)  (PreH1 : (cap_new = (Z.max (1) (cap)))) (PreH2 : (x > 0)) (PreH3 : (x = x0)) (PreH4 : (cap_new >= 1)) (PreH5 : (cap_new <= INT_MAX)),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
  **  (UIntArray.undef_seg rp_p_v 0 1 )
  **  (UIntArray.undef_seg rp_p_v 1 cap_new )
|--
  “ (cap_new = (Z.max (1) (cap))) ”
  &&  “ (x > 0) ”
  &&  “ (x = x0) ”
  &&  “ (cap_new >= 1) ”
  &&  “ (cap_new <= INT_MAX) ”
  &&  (((rp_p_v + (0 * sizeof(UINT)))) # UInt  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> 1)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_new)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> rp_p_v)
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
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (old)) (Zabs (size)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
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
