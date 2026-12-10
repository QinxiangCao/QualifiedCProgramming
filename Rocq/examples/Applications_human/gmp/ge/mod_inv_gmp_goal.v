From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_r_read0_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_tdiv_r_read0_strategy_proof.

Module Specs.
Module mod_inv_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (za: Z),
ALL (zp: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as p))) =>
  (“ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )))
  (fun '((_ as r), ((_ as a), (_ as p))) (_ : unit) =>
  (EX (inv: Z) ,
  “ (mod_inverse_spec zp za inv ) ”
  &&  (store_Z r inv )
  **  (store_Z a za )
  **  (store_Z p zp )))
  F.
End mod_inv_gmp.
Module mpz_odd_positive.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct"], i32)%ctype
  (fun x =>
  (“ (z > 0) ”
  &&  (store_Z x z )))
  (fun x retval =>
(orp
  (“ (retval = 1) ”
  &&  “ ((z % ( 2 ) ) = 1) ”
  &&  (store_Z x z ))
  (“ (retval = 0) ”
  &&  “ ((z % ( 2 ) ) = 0) ”
  &&  (store_Z x z ))))
  F.
End mpz_odd_positive.
Module mod_norm_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (zx: Z),
ALL (zp: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as x), (_ as p))) =>
  (“ (r <> 0) ”
  &&  “ (zp > 0) ”
  &&  (store_Z r old )
  **  (store_Z x zx )
  **  (store_Z p zp )))
  (fun '((_ as r), ((_ as x), (_ as p))) (_ : unit) =>
  (EX (out: Z) ,
  “ (mod_norm_spec zp zx out ) ”
  &&  (store_Z r out )
  **  (store_Z x zx )
  **  (store_Z p zp )))
  F.
End mod_norm_gmp.
Module mpz_tdiv_q_2exp.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u64], void)%ctype
  (fun '((_ as r), ((_ as u), (_ as cnt))) =>
  (“ (r = u) ”
  &&  “ (cnt >= 0) ”
  &&  “ ((cnt ÷ 32 ) <= INT_MAX) ”
  &&  (store_Z r z )))
  (fun '((_ as r), ((_ as u), (_ as cnt))) (_ : unit) =>
  (“ (r = u) ”
  &&  (store_Z r (Z.quot (z) ((Z.pow (2) (cnt)))) )))
  F.
End mpz_tdiv_q_2exp.
Module mpz_mul.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z1: Z),
ALL (z2: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), ((_ as op1), (_ as op2))) =>
  ((store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  (fun '((_ as rop), ((_ as op1), (_ as op2))) (_ : unit) =>
  ((store_Z rop (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  F.
Definition r_eq_op1 : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z1: Z),
ALL (z2: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), ((_ as op1), (_ as op2))) =>
  (“ (rop = op1) ”
  &&  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  (fun '((_ as rop), ((_ as op1), (_ as op2))) (_ : unit) =>
  (“ (rop = op1) ”
  &&  (store_Z op1 (z1 * z2 ) )
  **  (store_Z op2 z2 )))
  F.
End mpz_mul.
Module mpz_sgn.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], i32)%ctype
  (fun u =>
  ((store_Z u n )))
  (fun u retval =>
(orp
  (“ (n < 0) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z u n ))
(orp
  (“ (n = 0) ”
  &&  “ (retval = 0) ”
  &&  (store_Z u n ))
  (“ (n > 0) ”
  &&  “ (retval = 1) ”
  &&  (store_Z u n )))))
  F.
End mpz_sgn.
Module mpz_sub_ui.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u32], void)%ctype :=
  fun F =>
ALL (za: Z),
ALL (b0: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u32], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z a za )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (za - b0 ) )))
  F.
End mpz_sub_ui.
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
End mpz_set.
Module mpz_clear.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun r =>
  ((store_Z r n )))
  (fun r (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End mpz_clear.
Module mpz_init.
Definition abs : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun x (_ : unit) =>
  ((store_Z x 0 )))
  F.
End mpz_init.
Module free_mpz_struct.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End malloc_mpz_struct.
End Specs.

Module FnPtrSpec.
Module mod_inv_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_inv_gmp" ) ) Specs.mod_inv_gmp.low_level_spec.
End mod_inv_gmp.
Module mpz_odd_positive.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_odd_positive" ) ) Specs.mpz_odd_positive.default.
End mpz_odd_positive.
Module mod_norm_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_norm_gmp" ) ) Specs.mod_norm_gmp.low_level_spec.
End mod_norm_gmp.
Module mpz_tdiv_q_2exp.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_tdiv_q_2exp" ) ) Specs.mpz_tdiv_q_2exp.eq.
End mpz_tdiv_q_2exp.
Module mpz_mul.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_mul" ) ) Specs.mpz_mul.neq.
Definition r_eq_op1 : Assertion :=
  func_ptr_spec ( &( "mpz_mul" ) ) Specs.mpz_mul.r_eq_op1.
End mpz_mul.
Module mpz_sgn.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End mpz_sgn.
Module mpz_sub_ui.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_sub_ui" ) ) Specs.mpz_sub_ui.r_eq_a.
End mpz_sub_ui.
Module mpz_set_ui.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_set_ui" ) ) Specs.mpz_set_ui.default.
End mpz_set_ui.
Module mpz_set.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End mpz_set.
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module mpz_init.
Definition abs : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.abs.
End mpz_init.
Module free_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End malloc_mpz_struct.
End FnPtrSpec.

(*----- Function mpz_odd_positive -----*)

Definition mpz_odd_positive_safety_wit_1 :=
forall (z: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((( &( "limb0" ) )) # UInt  |->_)
  **  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_odd_positive_safety_wit_2 :=
forall (z: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((( &( "limb0" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0))
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_odd_positive_safety_wit_3 :=
forall (z: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) <> 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((( &( "limb0" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0))
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpz_odd_positive_safety_wit_4 :=
forall (z: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) = 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((( &( "limb0" ) )) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0))
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_odd_positive_entail_wit_1 :=
(
forall (z: Z) (x: Z)  (PreH1 : (z > 0)),
  (store_Z x z )
|--
  “ (z > 0) ”
  &&  (store_Z_read0 x z )
) \/
(
forall (z: Z) (x: Z)  (PreH1 : (z > 0)),
  (store_Z x z )
|--
  (store_Z_read0 x z )
).

Definition mpz_odd_positive_entail_wit_1_split_goal_spatial :=
forall (z: Z) (x: Z)  (PreH1 : (z > 0)),
  (store_Z x z )
|--
  (store_Z_read0 x z )
.

Definition mpz_odd_positive_entail_wit_2 :=
(
forall (z: Z) (x: Z)  (PreH1 : (z > 0)),
  (store_Z_read0 x z )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z)  (data: (@list Z)) ,
  “ (z > 0) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((list_to_Z (UINT_MOD) (data)) = (Zabs (z))) ”
  &&  “ ((last (data) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD data ) ”
  &&  “ (((@Zlength Z) (data)) = (Zabs (size))) ”
  &&  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
) \/
(
forall (z: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign z size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (z > 0)),
  (mpd_store_Z_compact_read0 ptr (Zabs (z)) (Zabs (size)) )
|--
  EX (data: (@list Z)) ,
  “ (z > 0) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((list_to_Z (UINT_MOD) (data)) = (Zabs (z))) ”
  &&  “ ((last (data) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD data ) ”
  &&  “ (((@Zlength Z) (data)) = (Zabs (size))) ”
  &&  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
).

Definition mpz_odd_positive_return_wit_1 :=
(
forall (z: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) = 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ (0 = 0) ”
  &&  “ ((z % ( 2 ) ) = 0) ”
  &&  (store_Z x z )
) \/
(
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) = 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ ((z % ( 2 ) ) = 0) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
).

Definition mpz_odd_positive_return_wit_1_split_goal_1 :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) = 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ ((z % ( 2 ) ) = 0) ”
.

Definition mpz_odd_positive_return_wit_1_split_goal_spatial :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) = 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
.

Definition mpz_odd_positive_return_wit_2 :=
(
forall (z: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) <> 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ (1 = 1) ”
  &&  “ ((z % ( 2 ) ) = 1) ”
  &&  (store_Z x z )
) \/
(
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) <> 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ ((z % ( 2 ) ) = 1) ”
  &&  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
).

Definition mpz_odd_positive_return_wit_2_split_goal_1 :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) <> 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ ((z % ( 2 ) ) = 1) ”
.

Definition mpz_odd_positive_return_wit_2_split_goal_spatial :=
forall (z: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))) (PreH8 : ((Z.land (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0) 1) <> 0)),
  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (z)) (Zabs (size)) )
.

Definition mpz_odd_positive_partial_solve_wit_1 :=
forall (z: Z) (x: Z) (ptr: Z) (size: Z) (cap: Z) (data: (@list Z))  (PreH1 : (z > 0)) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (same_sign z size )) (PreH4 : ((list_to_Z (UINT_MOD) (data)) = (Zabs (z)))) (PreH5 : ((last (data) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD data )) (PreH7 : (((@Zlength Z) (data)) = (Zabs (size)))),
  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.seg ptr 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
|--
  “ (z > 0) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (same_sign z size ) ”
  &&  “ ((list_to_Z (UINT_MOD) (data)) = (Zabs (z))) ”
  &&  “ ((last (data) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD data ) ”
  &&  “ (((@Zlength Z) (data)) = (Zabs (size))) ”
  &&  (((ptr + (0 * sizeof(UINT)))) # UInt  |-> (Znth (0 - 0 ) ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) 0))
  **  (UIntArray.missing_i ptr 0 0 1 ((@sublist Z) (0) (1) ((mpd_read0_data (data)))) )
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (UIntArray.seg ptr 1 (Zmax ((Zabs (size))) (1)) ((@sublist Z) (1) ((Zmax ((Zabs (size))) (1))) ((mpd_read0_data (data)))) )
  **  (UIntArray.undef_seg ptr (Zmax ((Zabs (size))) (1)) cap )
.

(*----- Function mod_inv_gmp -----*)

Definition mod_inv_gmp_safety_wit_1 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (prime zp )) (PreH9 : (0 < za)) (PreH10 : (za < zp)),
  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((( &( "odd" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_4)
  **  ((( &( "exp" ) )) # Ptr  |-> retval_3)
  **  ((( &( "base" ) )) # Ptr  |-> retval_2)
  **  ((( &( "result" ) )) # Ptr  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mod_inv_gmp_safety_wit_2 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z)  (PreH1 : (mod_norm_spec zp za out )) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (r <> 0)) (PreH7 : (a <> 0)) (PreH8 : (p <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)),
  (store_Z retval_3 zp )
  **  (store_Z p zp )
  **  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  ((( &( "odd" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_4)
  **  ((( &( "exp" ) )) # Ptr  |-> retval_3)
  **  ((( &( "base" ) )) # Ptr  |-> retval_2)
  **  ((( &( "result" ) )) # Ptr  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_Z r old )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mod_inv_gmp_safety_wit_3 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) < 0)) (PreH2 : (retval_5 = (-1))) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (store_Z retval_3 (zp - 2 ) )
  **  (store_Z p zp )
  **  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  ((( &( "odd" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_4)
  **  ((( &( "exp" ) )) # Ptr  |-> retval_3)
  **  ((( &( "base" ) )) # Ptr  |-> retval_2)
  **  ((( &( "result" ) )) # Ptr  |-> retval)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_Z r old )
|--
  “ False ”
.

Definition mod_inv_gmp_safety_wit_4 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (r <> 0)) (PreH2 : (a <> 0)) (PreH3 : (p <> 0)) (PreH4 : (result <> 0)) (PreH5 : (base <> 0)) (PreH6 : (exp <> 0)) (PreH7 : (tmp <> 0)) (PreH8 : (prime zp )) (PreH9 : (0 < za)) (PreH10 : (za < zp)) (PreH11 : (0 <= zresult)) (PreH12 : (zresult < zp)) (PreH13 : (0 <= zbase)) (PreH14 : (zbase < zp)) (PreH15 : (0 <= zexp)) (PreH16 : (same_sign s zexp )) (PreH17 : (mpz_div_qr_ret_ok s zexp )) (PreH18 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "exp" ) )) # Ptr  |-> exp)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z tmp ztmp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mod_inv_gmp_safety_wit_5 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((zexp % ( 2 ) ) = 1)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval = 0)),
  (store_Z exp zexp )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "exp" ) )) # Ptr  |-> exp)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
|--
  “ False ”
.

Definition mod_inv_gmp_safety_wit_6 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((zexp % ( 2 ) ) = 0)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval <> 0)),
  (store_Z exp zexp )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "exp" ) )) # Ptr  |-> exp)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
|--
  “ False ”
.

Definition mod_inv_gmp_safety_wit_7 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z)  (PreH1 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH2 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH3 : (retval = 1)) (PreH4 : ((zexp % ( 2 ) ) = 1)) (PreH5 : (s > 0)) (PreH6 : (r <> 0)) (PreH7 : (a <> 0)) (PreH8 : (p <> 0)) (PreH9 : (result <> 0)) (PreH10 : (base <> 0)) (PreH11 : (exp <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (prime zp )) (PreH14 : (0 < za)) (PreH15 : (za < zp)) (PreH16 : (0 <= zresult)) (PreH17 : (zresult < zp)) (PreH18 : (0 <= zbase)) (PreH19 : (zbase < zp)) (PreH20 : (0 <= zexp)) (PreH21 : (same_sign s zexp )) (PreH22 : (mpz_div_qr_ret_ok s zexp )) (PreH23 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH24 : (retval <> 0)),
  (store_Z base out_2 )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z result out )
  **  (store_Z exp zexp )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "exp" ) )) # Ptr  |-> exp)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mod_inv_gmp_safety_wit_8 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH2 : (retval = 0)) (PreH3 : ((zexp % ( 2 ) ) = 0)) (PreH4 : (s > 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (result <> 0)) (PreH9 : (base <> 0)) (PreH10 : (exp <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (prime zp )) (PreH13 : (0 < za)) (PreH14 : (za < zp)) (PreH15 : (0 <= zresult)) (PreH16 : (zresult < zp)) (PreH17 : (0 <= zbase)) (PreH18 : (zbase < zp)) (PreH19 : (0 <= zexp)) (PreH20 : (same_sign s zexp )) (PreH21 : (mpz_div_qr_ret_ok s zexp )) (PreH22 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH23 : (retval = 0)),
  (store_Z base out )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z exp zexp )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "exp" ) )) # Ptr  |-> exp)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z result zresult )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mod_inv_gmp_entail_wit_1_1 :=
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) = 0)) (PreH2 : (retval_5 = 0)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (store_Z retval_3 (zp - 2 ) )
  **  (store_Z p zp )
  **  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z r old )
|--
  EX (zresult: Z)  (zbase: Z)  (zexp: Z)  (ztmp: Z) ,
  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign retval_5 zexp ) ”
  &&  “ (mpz_div_qr_ret_ok retval_5 zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z retval zresult )
  **  (store_Z retval_2 zbase )
  **  (store_Z retval_3 zexp )
  **  (store_Z retval_4 ztmp )
) \/
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) = 0)) (PreH2 : (retval_5 = 0)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  TT && emp 
|--
  “ (mod_inv_pow_loop zp za 1 out (zp - 2 ) ) ”
  &&  “ (mpz_div_qr_ret_ok 0 (zp - 2 ) ) ”
  &&  “ (same_sign 0 (zp - 2 ) ) ”
  &&  “ (out < zp) ”
  &&  “ (0 <= out) ”
  &&  emp
).

Definition mod_inv_gmp_entail_wit_1_1_split_goal_1 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) = 0)) (PreH2 : (retval_5 = 0)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (mod_inv_pow_loop zp za 1 out (zp - 2 ) )
.

Definition mod_inv_gmp_entail_wit_1_1_split_goal_2 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) = 0)) (PreH2 : (retval_5 = 0)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (mpz_div_qr_ret_ok 0 (zp - 2 ) )
.

Definition mod_inv_gmp_entail_wit_1_1_split_goal_3 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) = 0)) (PreH2 : (retval_5 = 0)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (same_sign 0 (zp - 2 ) )
.

Definition mod_inv_gmp_entail_wit_1_1_split_goal_4 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) = 0)) (PreH2 : (retval_5 = 0)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (out < zp)
.

Definition mod_inv_gmp_entail_wit_1_1_split_goal_5 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) = 0)) (PreH2 : (retval_5 = 0)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (0 <= out)
.

Definition mod_inv_gmp_entail_wit_1_2 :=
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) > 0)) (PreH2 : (retval_5 = 1)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (store_Z retval_3 (zp - 2 ) )
  **  (store_Z p zp )
  **  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z r old )
|--
  EX (zresult: Z)  (zbase: Z)  (zexp: Z)  (ztmp: Z) ,
  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign retval_5 zexp ) ”
  &&  “ (mpz_div_qr_ret_ok retval_5 zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z retval zresult )
  **  (store_Z retval_2 zbase )
  **  (store_Z retval_3 zexp )
  **  (store_Z retval_4 ztmp )
) \/
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) > 0)) (PreH2 : (retval_5 = 1)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  TT && emp 
|--
  “ (mod_inv_pow_loop zp za 1 out (zp - 2 ) ) ”
  &&  “ (mpz_div_qr_ret_ok 1 (zp - 2 ) ) ”
  &&  “ (same_sign 1 (zp - 2 ) ) ”
  &&  “ (out < zp) ”
  &&  “ (0 <= out) ”
  &&  emp
).

Definition mod_inv_gmp_entail_wit_1_2_split_goal_1 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) > 0)) (PreH2 : (retval_5 = 1)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (mod_inv_pow_loop zp za 1 out (zp - 2 ) )
.

Definition mod_inv_gmp_entail_wit_1_2_split_goal_2 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) > 0)) (PreH2 : (retval_5 = 1)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (mpz_div_qr_ret_ok 1 (zp - 2 ) )
.

Definition mod_inv_gmp_entail_wit_1_2_split_goal_3 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) > 0)) (PreH2 : (retval_5 = 1)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (same_sign 1 (zp - 2 ) )
.

Definition mod_inv_gmp_entail_wit_1_2_split_goal_4 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) > 0)) (PreH2 : (retval_5 = 1)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (out < zp)
.

Definition mod_inv_gmp_entail_wit_1_2_split_goal_5 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z) (retval_5: Z)  (PreH1 : ((zp - 2 ) > 0)) (PreH2 : (retval_5 = 1)) (PreH3 : (mod_norm_spec zp za out )) (PreH4 : (retval_4 <> 0)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)),
  (0 <= out)
.

Definition mod_inv_gmp_entail_wit_2_1 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((zexp % ( 2 ) ) = 1)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval = 0)),
  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
|--
  “ (retval = 0) ”
  &&  “ ((zexp % ( 2 ) ) = 0) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval = 0) ”
  &&  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
.

Definition mod_inv_gmp_entail_wit_2_2 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((zexp % ( 2 ) ) = 0)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval = 0)),
  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
|--
  “ (retval = 0) ”
  &&  “ ((zexp % ( 2 ) ) = 0) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval = 0) ”
  &&  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
.

Definition mod_inv_gmp_entail_wit_3_1 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((zexp % ( 2 ) ) = 1)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval <> 0)),
  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
|--
  “ (retval = 1) ”
  &&  “ ((zexp % ( 2 ) ) = 1) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
.

Definition mod_inv_gmp_entail_wit_3_2 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((zexp % ( 2 ) ) = 0)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval <> 0)),
  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
|--
  “ (retval = 1) ”
  &&  “ ((zexp % ( 2 ) ) = 1) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
.

Definition mod_inv_gmp_entail_wit_4_1 :=
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out_2 )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z result out )
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
|--
  EX (zresult_2: Z)  (zbase_2: Z)  (zexp_2: Z)  (ztmp: Z) ,
  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult_2) ”
  &&  “ (zresult_2 < zp) ”
  &&  “ (0 <= zbase_2) ”
  &&  “ (zbase_2 < zp) ”
  &&  “ (0 <= zexp_2) ”
  &&  “ (same_sign retval_2 zexp_2 ) ”
  &&  “ (mpz_div_qr_ret_ok retval_2 zexp_2 ) ”
  &&  “ (mod_inv_pow_loop zp za zresult_2 zbase_2 zexp_2 ) ”
  &&  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult_2 )
  **  (store_Z base zbase_2 )
  **  (store_Z exp zexp_2 )
  **  (store_Z tmp ztmp )
) \/
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  TT && emp 
|--
  “ (0 <= out) ”
  &&  “ (out < zp) ”
  &&  “ (0 <= out_2) ”
  &&  “ (out_2 < zp) ”
  &&  “ (0 <= (Z.quot (zexp) ((Z.pow (2) (1))))) ”
  &&  “ (same_sign (-1) (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (mpz_div_qr_ret_ok (-1) (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (mod_inv_pow_loop zp za out out_2 (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  emp
).

Definition mod_inv_gmp_entail_wit_4_1_split_goal_1 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (0 <= out)
.

Definition mod_inv_gmp_entail_wit_4_1_split_goal_2 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (out < zp)
.

Definition mod_inv_gmp_entail_wit_4_1_split_goal_3 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (0 <= out_2)
.

Definition mod_inv_gmp_entail_wit_4_1_split_goal_4 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (out_2 < zp)
.

Definition mod_inv_gmp_entail_wit_4_1_split_goal_5 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (0 <= (Z.quot (zexp) ((Z.pow (2) (1)))))
.

Definition mod_inv_gmp_entail_wit_4_1_split_goal_6 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (same_sign (-1) (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_1_split_goal_7 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (mpz_div_qr_ret_ok (-1) (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_1_split_goal_8 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (mod_inv_pow_loop zp za out out_2 (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_2 :=
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out_2 )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z result out )
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
|--
  EX (zresult_2: Z)  (zbase_2: Z)  (zexp_2: Z)  (ztmp: Z) ,
  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult_2) ”
  &&  “ (zresult_2 < zp) ”
  &&  “ (0 <= zbase_2) ”
  &&  “ (zbase_2 < zp) ”
  &&  “ (0 <= zexp_2) ”
  &&  “ (same_sign retval_2 zexp_2 ) ”
  &&  “ (mpz_div_qr_ret_ok retval_2 zexp_2 ) ”
  &&  “ (mod_inv_pow_loop zp za zresult_2 zbase_2 zexp_2 ) ”
  &&  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult_2 )
  **  (store_Z base zbase_2 )
  **  (store_Z exp zexp_2 )
  **  (store_Z tmp ztmp )
) \/
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  TT && emp 
|--
  “ (mod_inv_pow_loop zp za out out_2 0 ) ”
  &&  “ (mpz_div_qr_ret_ok 0 0 ) ”
  &&  “ (same_sign 0 0 ) ”
  &&  “ (out_2 < zp) ”
  &&  “ (0 <= out_2) ”
  &&  “ (out < zp) ”
  &&  “ (0 <= out) ”
  &&  emp
).

Definition mod_inv_gmp_entail_wit_4_2_split_goal_1 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (mod_inv_pow_loop zp za out out_2 0 )
.

Definition mod_inv_gmp_entail_wit_4_2_split_goal_2 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (mpz_div_qr_ret_ok 0 0 )
.

Definition mod_inv_gmp_entail_wit_4_2_split_goal_3 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (same_sign 0 0 )
.

Definition mod_inv_gmp_entail_wit_4_2_split_goal_4 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (out_2 < zp)
.

Definition mod_inv_gmp_entail_wit_4_2_split_goal_5 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (0 <= out_2)
.

Definition mod_inv_gmp_entail_wit_4_2_split_goal_6 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (out < zp)
.

Definition mod_inv_gmp_entail_wit_4_2_split_goal_7 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (0 <= out)
.

Definition mod_inv_gmp_entail_wit_4_3 :=
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out_2 )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z result out )
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
|--
  EX (zresult_2: Z)  (zbase_2: Z)  (zexp_2: Z)  (ztmp: Z) ,
  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult_2) ”
  &&  “ (zresult_2 < zp) ”
  &&  “ (0 <= zbase_2) ”
  &&  “ (zbase_2 < zp) ”
  &&  “ (0 <= zexp_2) ”
  &&  “ (same_sign retval_2 zexp_2 ) ”
  &&  “ (mpz_div_qr_ret_ok retval_2 zexp_2 ) ”
  &&  “ (mod_inv_pow_loop zp za zresult_2 zbase_2 zexp_2 ) ”
  &&  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult_2 )
  **  (store_Z base zbase_2 )
  **  (store_Z exp zexp_2 )
  **  (store_Z tmp ztmp )
) \/
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  TT && emp 
|--
  “ (mod_inv_pow_loop zp za out out_2 (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (mpz_div_qr_ret_ok 1 (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (same_sign 1 (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (out_2 < zp) ”
  &&  “ (0 <= out_2) ”
  &&  “ (out < zp) ”
  &&  “ (0 <= out) ”
  &&  emp
).

Definition mod_inv_gmp_entail_wit_4_3_split_goal_1 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (mod_inv_pow_loop zp za out out_2 (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_3_split_goal_2 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (mpz_div_qr_ret_ok 1 (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_3_split_goal_3 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (same_sign 1 (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_3_split_goal_4 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (out_2 < zp)
.

Definition mod_inv_gmp_entail_wit_4_3_split_goal_5 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (0 <= out_2)
.

Definition mod_inv_gmp_entail_wit_4_3_split_goal_6 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (out < zp)
.

Definition mod_inv_gmp_entail_wit_4_3_split_goal_7 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH4 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH5 : (retval = 1)) (PreH6 : ((zexp % ( 2 ) ) = 1)) (PreH7 : (s > 0)) (PreH8 : (r <> 0)) (PreH9 : (a <> 0)) (PreH10 : (p <> 0)) (PreH11 : (result <> 0)) (PreH12 : (base <> 0)) (PreH13 : (exp <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (prime zp )) (PreH16 : (0 < za)) (PreH17 : (za < zp)) (PreH18 : (0 <= zresult)) (PreH19 : (zresult < zp)) (PreH20 : (0 <= zbase)) (PreH21 : (zbase < zp)) (PreH22 : (0 <= zexp)) (PreH23 : (same_sign s zexp )) (PreH24 : (mpz_div_qr_ret_ok s zexp )) (PreH25 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH26 : (retval <> 0)),
  (0 <= out)
.

Definition mod_inv_gmp_entail_wit_4_4 :=
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z result zresult )
|--
  EX (zresult_2: Z)  (zbase_2: Z)  (zexp_2: Z)  (ztmp: Z) ,
  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult_2) ”
  &&  “ (zresult_2 < zp) ”
  &&  “ (0 <= zbase_2) ”
  &&  “ (zbase_2 < zp) ”
  &&  “ (0 <= zexp_2) ”
  &&  “ (same_sign retval_2 zexp_2 ) ”
  &&  “ (mpz_div_qr_ret_ok retval_2 zexp_2 ) ”
  &&  “ (mod_inv_pow_loop zp za zresult_2 zbase_2 zexp_2 ) ”
  &&  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult_2 )
  **  (store_Z base zbase_2 )
  **  (store_Z exp zexp_2 )
  **  (store_Z tmp ztmp )
) \/
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  TT && emp 
|--
  “ (0 <= out) ”
  &&  “ (out < zp) ”
  &&  “ (0 <= (Z.quot (zexp) ((Z.pow (2) (1))))) ”
  &&  “ (same_sign (-1) (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (mpz_div_qr_ret_ok (-1) (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (mod_inv_pow_loop zp za zresult out (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  emp
).

Definition mod_inv_gmp_entail_wit_4_4_split_goal_1 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (0 <= out)
.

Definition mod_inv_gmp_entail_wit_4_4_split_goal_2 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (out < zp)
.

Definition mod_inv_gmp_entail_wit_4_4_split_goal_3 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (0 <= (Z.quot (zexp) ((Z.pow (2) (1)))))
.

Definition mod_inv_gmp_entail_wit_4_4_split_goal_4 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (same_sign (-1) (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_4_split_goal_5 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (mpz_div_qr_ret_ok (-1) (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_4_split_goal_6 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) < 0)) (PreH2 : (retval_2 = (-1))) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (mod_inv_pow_loop zp za zresult out (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_5 :=
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z result zresult )
|--
  EX (zresult_2: Z)  (zbase_2: Z)  (zexp_2: Z)  (ztmp: Z) ,
  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult_2) ”
  &&  “ (zresult_2 < zp) ”
  &&  “ (0 <= zbase_2) ”
  &&  “ (zbase_2 < zp) ”
  &&  “ (0 <= zexp_2) ”
  &&  “ (same_sign retval_2 zexp_2 ) ”
  &&  “ (mpz_div_qr_ret_ok retval_2 zexp_2 ) ”
  &&  “ (mod_inv_pow_loop zp za zresult_2 zbase_2 zexp_2 ) ”
  &&  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult_2 )
  **  (store_Z base zbase_2 )
  **  (store_Z exp zexp_2 )
  **  (store_Z tmp ztmp )
) \/
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  TT && emp 
|--
  “ (mod_inv_pow_loop zp za zresult out 0 ) ”
  &&  “ (mpz_div_qr_ret_ok 0 0 ) ”
  &&  “ (same_sign 0 0 ) ”
  &&  “ (out < zp) ”
  &&  “ (0 <= out) ”
  &&  emp
).

Definition mod_inv_gmp_entail_wit_4_5_split_goal_1 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (mod_inv_pow_loop zp za zresult out 0 )
.

Definition mod_inv_gmp_entail_wit_4_5_split_goal_2 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (mpz_div_qr_ret_ok 0 0 )
.

Definition mod_inv_gmp_entail_wit_4_5_split_goal_3 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (same_sign 0 0 )
.

Definition mod_inv_gmp_entail_wit_4_5_split_goal_4 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (out < zp)
.

Definition mod_inv_gmp_entail_wit_4_5_split_goal_5 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (0 <= out)
.

Definition mod_inv_gmp_entail_wit_4_6 :=
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  ((( &( "odd" ) )) # Int  |-> retval)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z result zresult )
|--
  EX (zresult_2: Z)  (zbase_2: Z)  (zexp_2: Z)  (ztmp: Z) ,
  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult_2) ”
  &&  “ (zresult_2 < zp) ”
  &&  “ (0 <= zbase_2) ”
  &&  “ (zbase_2 < zp) ”
  &&  “ (0 <= zexp_2) ”
  &&  “ (same_sign retval_2 zexp_2 ) ”
  &&  “ (mpz_div_qr_ret_ok retval_2 zexp_2 ) ”
  &&  “ (mod_inv_pow_loop zp za zresult_2 zbase_2 zexp_2 ) ”
  &&  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult_2 )
  **  (store_Z base zbase_2 )
  **  (store_Z exp zexp_2 )
  **  (store_Z tmp ztmp )
) \/
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  TT && emp 
|--
  “ (mod_inv_pow_loop zp za zresult out (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (mpz_div_qr_ret_ok 1 (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (same_sign 1 (Z.quot (zexp) ((Z.pow (2) (1)))) ) ”
  &&  “ (out < zp) ”
  &&  “ (0 <= out) ”
  &&  emp
).

Definition mod_inv_gmp_entail_wit_4_6_split_goal_1 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (mod_inv_pow_loop zp za zresult out (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_6_split_goal_2 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (mpz_div_qr_ret_ok 1 (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_6_split_goal_3 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (same_sign 1 (Z.quot (zexp) ((Z.pow (2) (1)))) )
.

Definition mod_inv_gmp_entail_wit_4_6_split_goal_4 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (out < zp)
.

Definition mod_inv_gmp_entail_wit_4_6_split_goal_5 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (retval_2: Z)  (PreH1 : ((Z.quot (zexp) ((Z.pow (2) (1)))) > 0)) (PreH2 : (retval_2 = 1)) (PreH3 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH4 : (retval = 0)) (PreH5 : ((zexp % ( 2 ) ) = 0)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval = 0)),
  (0 <= out)
.

Definition mod_inv_gmp_return_wit_1 :=
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  (store_Z r zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  EX (inv: Z) ,
  “ (mod_inverse_spec zp za inv ) ”
  &&  (store_Z r inv )
  **  (store_Z a za )
  **  (store_Z p zp )
) \/
(
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  TT && emp 
|--
  “ (mod_inverse_spec zp za zresult ) ”
  &&  emp
).

Definition mod_inv_gmp_return_wit_1_split_goal_1 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  (mod_inverse_spec zp za zresult )
.

Definition mod_inv_gmp_partial_solve_wit_1 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z)  (PreH1 : (r <> 0)) (PreH2 : (a <> 0)) (PreH3 : (p <> 0)) (PreH4 : (prime zp )) (PreH5 : (0 < za)) (PreH6 : (za < zp)),
  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_2 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (prime zp )) (PreH6 : (0 < za)) (PreH7 : (za < zp)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_3 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (prime zp )) (PreH6 : (0 < za)) (PreH7 : (za < zp)),
  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_4 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (r <> 0)) (PreH4 : (a <> 0)) (PreH5 : (p <> 0)) (PreH6 : (prime zp )) (PreH7 : (0 < za)) (PreH8 : (za < zp)),
  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_5 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (r <> 0)) (PreH4 : (a <> 0)) (PreH5 : (p <> 0)) (PreH6 : (prime zp )) (PreH7 : (0 < za)) (PreH8 : (za < zp)),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_6 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (prime zp )) (PreH8 : (0 < za)) (PreH9 : (za < zp)),
  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_7 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (prime zp )) (PreH8 : (0 < za)) (PreH9 : (za < zp)),
  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_8 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (prime zp )) (PreH9 : (0 < za)) (PreH10 : (za < zp)),
  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_4)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_9 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (prime zp )) (PreH9 : (0 < za)) (PreH10 : (za < zp)),
  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (1 = 1) ”
  &&  “ (0 <= 1) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z retval 0 )
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_10 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (prime zp )) (PreH9 : (0 < za)) (PreH10 : (za < zp)),
  (store_Z retval 1 )
  **  (store_Z retval_4 0 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z retval_4 0 )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z r old )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_11 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (prime zp )) (PreH9 : (0 < za)) (PreH10 : (za < zp)),
  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z r old )
  **  (store_Z p zp )
|--
  “ (retval_2 <> 0) ”
  &&  “ (zp > 0) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z retval_4 za )
  **  (store_Z p zp )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z retval_3 0 )
  **  (store_Z r old )
.

Definition mod_inv_gmp_partial_solve_wit_12 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z)  (PreH1 : (mod_norm_spec zp za out )) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (r <> 0)) (PreH7 : (a <> 0)) (PreH8 : (p <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)),
  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z p zp )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z retval_3 0 )
  **  (store_Z r old )
|--
  “ (mod_norm_spec zp za out ) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z retval_3 0 )
  **  (store_Z p zp )
  **  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z r old )
.

Definition mod_inv_gmp_partial_solve_wit_13 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z)  (PreH1 : (mod_norm_spec zp za out )) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (r <> 0)) (PreH7 : (a <> 0)) (PreH8 : (p <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)),
  (store_Z retval_3 zp )
  **  (store_Z p zp )
  **  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z r old )
|--
  “ (retval_3 = retval_3) ”
  &&  “ (2 = 2) ”
  &&  “ (0 <= 2) ”
  &&  “ (mod_norm_spec zp za out ) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z retval_3 zp )
  **  (store_Z p zp )
  **  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z r old )
.

Definition mod_inv_gmp_partial_solve_wit_14 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (out: Z)  (PreH1 : (mod_norm_spec zp za out )) (PreH2 : (retval_4 <> 0)) (PreH3 : (retval_3 <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (r <> 0)) (PreH7 : (a <> 0)) (PreH8 : (p <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)),
  (store_Z retval_3 (zp - 2 ) )
  **  (store_Z p zp )
  **  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z r old )
|--
  “ (mod_norm_spec zp za out ) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z retval_3 (zp - 2 ) )
  **  (store_Z p zp )
  **  (store_Z retval_2 out )
  **  (store_Z retval_4 za )
  **  (store_Z a za )
  **  (store_Z retval 1 )
  **  (store_Z r old )
.

Definition mod_inv_gmp_partial_solve_wit_15_pure :=
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s > 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "exp" ) )) # Ptr  |-> exp)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z tmp ztmp )
|--
  “ (zexp > 0) ”
) \/
(
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= INT_MAX)) (PreH2 : (s >= INT_MIN)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "exp" ) )) # Ptr  |-> exp)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z tmp ztmp )
|--
  “ (zexp > 0) ”
).

Definition mod_inv_gmp_partial_solve_wit_15_pure_split_goal_1 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= INT_MAX)) (PreH2 : (s >= INT_MIN)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "result" ) )) # Ptr  |-> result)
  **  ((( &( "base" ) )) # Ptr  |-> base)
  **  ((( &( "exp" ) )) # Ptr  |-> exp)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "odd" ) )) # Int  |->_)
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z tmp ztmp )
|--
  “ (zexp > 0) ”
.

Definition mod_inv_gmp_partial_solve_wit_15_aux :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s > 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z tmp ztmp )
|--
  “ (zexp > 0) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
.

Definition mod_inv_gmp_partial_solve_wit_15 := mod_inv_gmp_partial_solve_wit_15_pure -> mod_inv_gmp_partial_solve_wit_15_aux.

Definition mod_inv_gmp_partial_solve_wit_16 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((zexp % ( 2 ) ) = 1)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval <> 0)),
  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
|--
  “ (retval = 1) ”
  &&  “ ((zexp % ( 2 ) ) = 1) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z tmp ztmp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_17 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : ((zexp % ( 2 ) ) = 1)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval <> 0)),
  (store_Z tmp (zresult * zbase ) )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (result <> 0) ”
  &&  “ (zp > 0) ”
  &&  “ (retval = 1) ”
  &&  “ ((zexp % ( 2 ) ) = 1) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z result zresult )
  **  (store_Z tmp (zresult * zbase ) )
  **  (store_Z p zp )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
.

Definition mod_inv_gmp_partial_solve_wit_18 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH2 : (retval = 1)) (PreH3 : ((zexp % ( 2 ) ) = 1)) (PreH4 : (s > 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (result <> 0)) (PreH9 : (base <> 0)) (PreH10 : (exp <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (prime zp )) (PreH13 : (0 < za)) (PreH14 : (za < zp)) (PreH15 : (0 <= zresult)) (PreH16 : (zresult < zp)) (PreH17 : (0 <= zbase)) (PreH18 : (zbase < zp)) (PreH19 : (0 <= zexp)) (PreH20 : (same_sign s zexp )) (PreH21 : (mpz_div_qr_ret_ok s zexp )) (PreH22 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH23 : (retval <> 0)),
  (store_Z result out )
  **  (store_Z tmp (zresult * zbase ) )
  **  (store_Z p zp )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
|--
  “ (mod_norm_spec zp (zresult * zbase ) out ) ”
  &&  “ (retval = 1) ”
  &&  “ ((zexp % ( 2 ) ) = 1) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z tmp (zresult * zbase ) )
  **  (store_Z base zbase )
  **  (store_Z result out )
  **  (store_Z p zp )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
.

Definition mod_inv_gmp_partial_solve_wit_19 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((zexp % ( 2 ) ) = 0)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval = 0)),
  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z tmp ztmp )
|--
  “ (retval = 0) ”
  &&  “ ((zexp % ( 2 ) ) = 0) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval = 0) ”
  &&  (store_Z tmp ztmp )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
.

Definition mod_inv_gmp_partial_solve_wit_20 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH2 : (retval = 1)) (PreH3 : ((zexp % ( 2 ) ) = 1)) (PreH4 : (s > 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (result <> 0)) (PreH9 : (base <> 0)) (PreH10 : (exp <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (prime zp )) (PreH13 : (0 < za)) (PreH14 : (za < zp)) (PreH15 : (0 <= zresult)) (PreH16 : (zresult < zp)) (PreH17 : (0 <= zbase)) (PreH18 : (zbase < zp)) (PreH19 : (0 <= zexp)) (PreH20 : (same_sign s zexp )) (PreH21 : (mpz_div_qr_ret_ok s zexp )) (PreH22 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH23 : (retval <> 0)),
  (store_Z tmp zbase )
  **  (store_Z base zbase )
  **  (store_Z result out )
  **  (store_Z p zp )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
|--
  “ (tmp = tmp) ”
  &&  “ (mod_norm_spec zp (zresult * zbase ) out ) ”
  &&  “ (retval = 1) ”
  &&  “ ((zexp % ( 2 ) ) = 1) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z tmp zbase )
  **  (store_Z base zbase )
  **  (store_Z result out )
  **  (store_Z p zp )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
.

Definition mod_inv_gmp_partial_solve_wit_21 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ((zexp % ( 2 ) ) = 0)) (PreH3 : (s > 0)) (PreH4 : (r <> 0)) (PreH5 : (a <> 0)) (PreH6 : (p <> 0)) (PreH7 : (result <> 0)) (PreH8 : (base <> 0)) (PreH9 : (exp <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (prime zp )) (PreH12 : (0 < za)) (PreH13 : (za < zp)) (PreH14 : (0 <= zresult)) (PreH15 : (zresult < zp)) (PreH16 : (0 <= zbase)) (PreH17 : (zbase < zp)) (PreH18 : (0 <= zexp)) (PreH19 : (same_sign s zexp )) (PreH20 : (mpz_div_qr_ret_ok s zexp )) (PreH21 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH22 : (retval = 0)),
  (store_Z tmp zbase )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
|--
  “ (tmp = tmp) ”
  &&  “ (retval = 0) ”
  &&  “ ((zexp % ( 2 ) ) = 0) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval = 0) ”
  &&  (store_Z tmp zbase )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
.

Definition mod_inv_gmp_partial_solve_wit_22 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z)  (PreH1 : (tmp = tmp)) (PreH2 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH3 : (retval = 1)) (PreH4 : ((zexp % ( 2 ) ) = 1)) (PreH5 : (s > 0)) (PreH6 : (r <> 0)) (PreH7 : (a <> 0)) (PreH8 : (p <> 0)) (PreH9 : (result <> 0)) (PreH10 : (base <> 0)) (PreH11 : (exp <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (prime zp )) (PreH14 : (0 < za)) (PreH15 : (za < zp)) (PreH16 : (0 <= zresult)) (PreH17 : (zresult < zp)) (PreH18 : (0 <= zbase)) (PreH19 : (zbase < zp)) (PreH20 : (0 <= zexp)) (PreH21 : (same_sign s zexp )) (PreH22 : (mpz_div_qr_ret_ok s zexp )) (PreH23 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH24 : (retval <> 0)),
  (store_Z tmp (zbase * zbase ) )
  **  (store_Z base zbase )
  **  (store_Z result out )
  **  (store_Z p zp )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
|--
  “ (base <> 0) ”
  &&  “ (zp > 0) ”
  &&  “ (mod_norm_spec zp (zresult * zbase ) out ) ”
  &&  “ (retval = 1) ”
  &&  “ ((zexp % ( 2 ) ) = 1) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z base zbase )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z result out )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
.

Definition mod_inv_gmp_partial_solve_wit_23 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z)  (PreH1 : (tmp = tmp)) (PreH2 : (retval = 0)) (PreH3 : ((zexp % ( 2 ) ) = 0)) (PreH4 : (s > 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (result <> 0)) (PreH9 : (base <> 0)) (PreH10 : (exp <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (prime zp )) (PreH13 : (0 < za)) (PreH14 : (za < zp)) (PreH15 : (0 <= zresult)) (PreH16 : (zresult < zp)) (PreH17 : (0 <= zbase)) (PreH18 : (zbase < zp)) (PreH19 : (0 <= zexp)) (PreH20 : (same_sign s zexp )) (PreH21 : (mpz_div_qr_ret_ok s zexp )) (PreH22 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH23 : (retval = 0)),
  (store_Z tmp (zbase * zbase ) )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
|--
  “ (base <> 0) ”
  &&  “ (zp > 0) ”
  &&  “ (retval = 0) ”
  &&  “ ((zexp % ( 2 ) ) = 0) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval = 0) ”
  &&  (store_Z base zbase )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z result zresult )
.

Definition mod_inv_gmp_partial_solve_wit_24 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z)  (PreH1 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH2 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH3 : (retval = 1)) (PreH4 : ((zexp % ( 2 ) ) = 1)) (PreH5 : (s > 0)) (PreH6 : (r <> 0)) (PreH7 : (a <> 0)) (PreH8 : (p <> 0)) (PreH9 : (result <> 0)) (PreH10 : (base <> 0)) (PreH11 : (exp <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (prime zp )) (PreH14 : (0 < za)) (PreH15 : (za < zp)) (PreH16 : (0 <= zresult)) (PreH17 : (zresult < zp)) (PreH18 : (0 <= zbase)) (PreH19 : (zbase < zp)) (PreH20 : (0 <= zexp)) (PreH21 : (same_sign s zexp )) (PreH22 : (mpz_div_qr_ret_ok s zexp )) (PreH23 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH24 : (retval <> 0)),
  (store_Z base out_2 )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z result out )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
|--
  “ (exp = exp) ”
  &&  “ (1 >= 0) ”
  &&  “ ((1 ÷ 32 ) <= INT_MAX) ”
  &&  “ (mod_norm_spec zp (zbase * zbase ) out_2 ) ”
  &&  “ (mod_norm_spec zp (zresult * zbase ) out ) ”
  &&  “ (retval = 1) ”
  &&  “ ((zexp % ( 2 ) ) = 1) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z exp zexp )
  **  (store_Z base out_2 )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z result out )
  **  (store_Z r old )
  **  (store_Z a za )
.

Definition mod_inv_gmp_partial_solve_wit_25 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH2 : (retval = 0)) (PreH3 : ((zexp % ( 2 ) ) = 0)) (PreH4 : (s > 0)) (PreH5 : (r <> 0)) (PreH6 : (a <> 0)) (PreH7 : (p <> 0)) (PreH8 : (result <> 0)) (PreH9 : (base <> 0)) (PreH10 : (exp <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (prime zp )) (PreH13 : (0 < za)) (PreH14 : (za < zp)) (PreH15 : (0 <= zresult)) (PreH16 : (zresult < zp)) (PreH17 : (0 <= zbase)) (PreH18 : (zbase < zp)) (PreH19 : (0 <= zexp)) (PreH20 : (same_sign s zexp )) (PreH21 : (mpz_div_qr_ret_ok s zexp )) (PreH22 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH23 : (retval = 0)),
  (store_Z base out )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z exp zexp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z result zresult )
|--
  “ (exp = exp) ”
  &&  “ (1 >= 0) ”
  &&  “ ((1 ÷ 32 ) <= INT_MAX) ”
  &&  “ (mod_norm_spec zp (zbase * zbase ) out ) ”
  &&  “ (retval = 0) ”
  &&  “ ((zexp % ( 2 ) ) = 0) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval = 0) ”
  &&  (store_Z exp zexp )
  **  (store_Z base out )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z result zresult )
.

Definition mod_inv_gmp_partial_solve_wit_26 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z) (out_2: Z)  (PreH1 : (exp = exp)) (PreH2 : (mod_norm_spec zp (zbase * zbase ) out_2 )) (PreH3 : (mod_norm_spec zp (zresult * zbase ) out )) (PreH4 : (retval = 1)) (PreH5 : ((zexp % ( 2 ) ) = 1)) (PreH6 : (s > 0)) (PreH7 : (r <> 0)) (PreH8 : (a <> 0)) (PreH9 : (p <> 0)) (PreH10 : (result <> 0)) (PreH11 : (base <> 0)) (PreH12 : (exp <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (prime zp )) (PreH15 : (0 < za)) (PreH16 : (za < zp)) (PreH17 : (0 <= zresult)) (PreH18 : (zresult < zp)) (PreH19 : (0 <= zbase)) (PreH20 : (zbase < zp)) (PreH21 : (0 <= zexp)) (PreH22 : (same_sign s zexp )) (PreH23 : (mpz_div_qr_ret_ok s zexp )) (PreH24 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH25 : (retval <> 0)),
  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out_2 )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z result out )
  **  (store_Z r old )
  **  (store_Z a za )
|--
  “ (mod_norm_spec zp (zbase * zbase ) out_2 ) ”
  &&  “ (mod_norm_spec zp (zresult * zbase ) out ) ”
  &&  “ (retval = 1) ”
  &&  “ ((zexp % ( 2 ) ) = 1) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out_2 )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z result out )
  **  (store_Z r old )
  **  (store_Z a za )
.

Definition mod_inv_gmp_partial_solve_wit_27 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (retval: Z) (out: Z)  (PreH1 : (exp = exp)) (PreH2 : (mod_norm_spec zp (zbase * zbase ) out )) (PreH3 : (retval = 0)) (PreH4 : ((zexp % ( 2 ) ) = 0)) (PreH5 : (s > 0)) (PreH6 : (r <> 0)) (PreH7 : (a <> 0)) (PreH8 : (p <> 0)) (PreH9 : (result <> 0)) (PreH10 : (base <> 0)) (PreH11 : (exp <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (prime zp )) (PreH14 : (0 < za)) (PreH15 : (za < zp)) (PreH16 : (0 <= zresult)) (PreH17 : (zresult < zp)) (PreH18 : (0 <= zbase)) (PreH19 : (zbase < zp)) (PreH20 : (0 <= zexp)) (PreH21 : (same_sign s zexp )) (PreH22 : (mpz_div_qr_ret_ok s zexp )) (PreH23 : (mod_inv_pow_loop zp za zresult zbase zexp )) (PreH24 : (retval = 0)),
  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z result zresult )
|--
  “ (mod_norm_spec zp (zbase * zbase ) out ) ”
  &&  “ (retval = 0) ”
  &&  “ ((zexp % ( 2 ) ) = 0) ”
  &&  “ (s > 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  “ (retval = 0) ”
  &&  (store_Z exp (Z.quot (zexp) ((Z.pow (2) (1)))) )
  **  (store_Z base out )
  **  (store_Z tmp (zbase * zbase ) )
  **  (store_Z p zp )
  **  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z result zresult )
.

Definition mod_inv_gmp_partial_solve_wit_28 :=
forall (old: Z) (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z result zresult )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z tmp ztmp )
|--
  “ (s <= 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  (store_Z r old )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z tmp ztmp )
.

Definition mod_inv_gmp_partial_solve_wit_29 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (ztmp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
  **  (store_Z tmp ztmp )
|--
  “ (s <= 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  (store_Z tmp ztmp )
  **  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
.

Definition mod_inv_gmp_partial_solve_wit_30 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
|--
  “ (s <= 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((tmp)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
.

Definition mod_inv_gmp_partial_solve_wit_31 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
  **  (store_Z exp zexp )
|--
  “ (s <= 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  (store_Z exp zexp )
  **  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
.

Definition mod_inv_gmp_partial_solve_wit_32 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  ((&((exp)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((exp)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((exp)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
|--
  “ (s <= 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  ((&((exp)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((exp)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((exp)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
.

Definition mod_inv_gmp_partial_solve_wit_33 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
  **  (store_Z base zbase )
|--
  “ (s <= 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  (store_Z base zbase )
  **  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_34 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  ((&((base)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((base)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((base)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (s <= 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  ((&((base)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((base)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((base)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_35 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  (store_Z r zresult )
  **  (store_Z result zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (s <= 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  (store_Z result zresult )
  **  (store_Z r zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Definition mod_inv_gmp_partial_solve_wit_36 :=
forall (za: Z) (zp: Z) (r: Z) (a: Z) (p: Z) (zresult: Z) (zbase: Z) (zexp: Z) (result: Z) (base: Z) (exp: Z) (tmp: Z) (s: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (s <= 0)) (PreH2 : (r <> 0)) (PreH3 : (a <> 0)) (PreH4 : (p <> 0)) (PreH5 : (result <> 0)) (PreH6 : (base <> 0)) (PreH7 : (exp <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (prime zp )) (PreH10 : (0 < za)) (PreH11 : (za < zp)) (PreH12 : (0 <= zresult)) (PreH13 : (zresult < zp)) (PreH14 : (0 <= zbase)) (PreH15 : (zbase < zp)) (PreH16 : (0 <= zexp)) (PreH17 : (same_sign s zexp )) (PreH18 : (mpz_div_qr_ret_ok s zexp )) (PreH19 : (mod_inv_pow_loop zp za zresult zbase zexp )),
  ((&((result)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((result)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((result)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z r zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
|--
  “ (s <= 0) ”
  &&  “ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (result <> 0) ”
  &&  “ (base <> 0) ”
  &&  “ (exp <> 0) ”
  &&  “ (tmp <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  “ (0 <= zresult) ”
  &&  “ (zresult < zp) ”
  &&  “ (0 <= zbase) ”
  &&  “ (zbase < zp) ”
  &&  “ (0 <= zexp) ”
  &&  “ (same_sign s zexp ) ”
  &&  “ (mpz_div_qr_ret_ok s zexp ) ”
  &&  “ (mod_inv_pow_loop zp za zresult zbase zexp ) ”
  &&  ((&((result)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((result)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((result)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z r zresult )
  **  (store_Z a za )
  **  (store_Z p zp )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.
Include mpz_tdiv_r_read0_Strategy_Correct.

Axiom proof_of_mpz_odd_positive_safety_wit_1 : mpz_odd_positive_safety_wit_1.
Axiom proof_of_mpz_odd_positive_safety_wit_2 : mpz_odd_positive_safety_wit_2.
Axiom proof_of_mpz_odd_positive_safety_wit_3 : mpz_odd_positive_safety_wit_3.
Axiom proof_of_mpz_odd_positive_safety_wit_4 : mpz_odd_positive_safety_wit_4.
Axiom proof_of_mpz_odd_positive_entail_wit_1 : mpz_odd_positive_entail_wit_1.
Axiom proof_of_mpz_odd_positive_entail_wit_2 : mpz_odd_positive_entail_wit_2.
Axiom proof_of_mpz_odd_positive_return_wit_1 : mpz_odd_positive_return_wit_1.
Axiom proof_of_mpz_odd_positive_return_wit_2 : mpz_odd_positive_return_wit_2.
Axiom proof_of_mpz_odd_positive_partial_solve_wit_1 : mpz_odd_positive_partial_solve_wit_1.
Axiom proof_of_mod_inv_gmp_safety_wit_1 : mod_inv_gmp_safety_wit_1.
Axiom proof_of_mod_inv_gmp_safety_wit_2 : mod_inv_gmp_safety_wit_2.
Axiom proof_of_mod_inv_gmp_safety_wit_3 : mod_inv_gmp_safety_wit_3.
Axiom proof_of_mod_inv_gmp_safety_wit_4 : mod_inv_gmp_safety_wit_4.
Axiom proof_of_mod_inv_gmp_safety_wit_5 : mod_inv_gmp_safety_wit_5.
Axiom proof_of_mod_inv_gmp_safety_wit_6 : mod_inv_gmp_safety_wit_6.
Axiom proof_of_mod_inv_gmp_safety_wit_7 : mod_inv_gmp_safety_wit_7.
Axiom proof_of_mod_inv_gmp_safety_wit_8 : mod_inv_gmp_safety_wit_8.
Axiom proof_of_mod_inv_gmp_entail_wit_1_1 : mod_inv_gmp_entail_wit_1_1.
Axiom proof_of_mod_inv_gmp_entail_wit_1_2 : mod_inv_gmp_entail_wit_1_2.
Axiom proof_of_mod_inv_gmp_entail_wit_2_1 : mod_inv_gmp_entail_wit_2_1.
Axiom proof_of_mod_inv_gmp_entail_wit_2_2 : mod_inv_gmp_entail_wit_2_2.
Axiom proof_of_mod_inv_gmp_entail_wit_3_1 : mod_inv_gmp_entail_wit_3_1.
Axiom proof_of_mod_inv_gmp_entail_wit_3_2 : mod_inv_gmp_entail_wit_3_2.
Axiom proof_of_mod_inv_gmp_entail_wit_4_1 : mod_inv_gmp_entail_wit_4_1.
Axiom proof_of_mod_inv_gmp_entail_wit_4_2 : mod_inv_gmp_entail_wit_4_2.
Axiom proof_of_mod_inv_gmp_entail_wit_4_3 : mod_inv_gmp_entail_wit_4_3.
Axiom proof_of_mod_inv_gmp_entail_wit_4_4 : mod_inv_gmp_entail_wit_4_4.
Axiom proof_of_mod_inv_gmp_entail_wit_4_5 : mod_inv_gmp_entail_wit_4_5.
Axiom proof_of_mod_inv_gmp_entail_wit_4_6 : mod_inv_gmp_entail_wit_4_6.
Axiom proof_of_mod_inv_gmp_return_wit_1 : mod_inv_gmp_return_wit_1.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_1 : mod_inv_gmp_partial_solve_wit_1.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_2 : mod_inv_gmp_partial_solve_wit_2.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_3 : mod_inv_gmp_partial_solve_wit_3.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_4 : mod_inv_gmp_partial_solve_wit_4.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_5 : mod_inv_gmp_partial_solve_wit_5.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_6 : mod_inv_gmp_partial_solve_wit_6.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_7 : mod_inv_gmp_partial_solve_wit_7.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_8 : mod_inv_gmp_partial_solve_wit_8.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_9 : mod_inv_gmp_partial_solve_wit_9.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_10 : mod_inv_gmp_partial_solve_wit_10.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_11 : mod_inv_gmp_partial_solve_wit_11.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_12 : mod_inv_gmp_partial_solve_wit_12.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_13 : mod_inv_gmp_partial_solve_wit_13.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_14 : mod_inv_gmp_partial_solve_wit_14.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_15_pure : mod_inv_gmp_partial_solve_wit_15_pure.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_15 : mod_inv_gmp_partial_solve_wit_15.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_16 : mod_inv_gmp_partial_solve_wit_16.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_17 : mod_inv_gmp_partial_solve_wit_17.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_18 : mod_inv_gmp_partial_solve_wit_18.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_19 : mod_inv_gmp_partial_solve_wit_19.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_20 : mod_inv_gmp_partial_solve_wit_20.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_21 : mod_inv_gmp_partial_solve_wit_21.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_22 : mod_inv_gmp_partial_solve_wit_22.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_23 : mod_inv_gmp_partial_solve_wit_23.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_24 : mod_inv_gmp_partial_solve_wit_24.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_25 : mod_inv_gmp_partial_solve_wit_25.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_26 : mod_inv_gmp_partial_solve_wit_26.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_27 : mod_inv_gmp_partial_solve_wit_27.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_28 : mod_inv_gmp_partial_solve_wit_28.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_29 : mod_inv_gmp_partial_solve_wit_29.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_30 : mod_inv_gmp_partial_solve_wit_30.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_31 : mod_inv_gmp_partial_solve_wit_31.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_32 : mod_inv_gmp_partial_solve_wit_32.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_33 : mod_inv_gmp_partial_solve_wit_33.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_34 : mod_inv_gmp_partial_solve_wit_34.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_35 : mod_inv_gmp_partial_solve_wit_35.
Axiom proof_of_mod_inv_gmp_partial_solve_wit_36 : mod_inv_gmp_partial_solve_wit_36.

End VC_Correct.
