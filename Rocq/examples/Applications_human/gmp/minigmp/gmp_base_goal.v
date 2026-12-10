From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_base_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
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
Module mpn_mul_1.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * u32;  * u32; i32; u32], u32)%ctype
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) =>
  (“ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )))
  (fun '((_ as rp), ((_ as up), ((_ as n), (_ as vl)))) retval =>
  (EX (l': (@list Z))  (val': Z) ,
  “ (((@Zlength Z) (l')) = n) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val') ”
  &&  “ ((val' + (retval * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl )) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.full rp n l' )))
  F.
End mpn_mul_1.
Module mpn_cmp4.
Definition default : naive_C_Rules.Spec ([ * u32; i32;  * u32; i32], i32)%ctype :=
  fun F =>
ALL (val1: Z),
ALL (val2: Z),
HoareFun ([ * u32; i32;  * u32; i32], i32)%ctype
  (fun '((_ as ap), ((_ as an), ((_ as bp), (_ as bn)))) =>
  (“ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )))
  (fun '((_ as ap), ((_ as an), ((_ as bp), (_ as bn)))) retval =>
(orp
  (“ (val1 < val2) ”
  &&  “ (retval = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn ))
(orp
  (“ (val1 = val2) ”
  &&  “ (retval = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn ))
  (“ (val1 > val2) ”
  &&  “ (retval = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )))))
  F.
End mpn_cmp4.
Module mpn_cmp.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32], i32)%ctype :=
  fun F =>
ALL (val1: Z),
ALL (val2: Z),
HoareFun ([ * u32;  * u32; i32], i32)%ctype
  (fun '((_ as ap), ((_ as bp), (_ as n))) =>
  (“ (0 <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )))
  (fun '((_ as ap), ((_ as bp), (_ as n))) retval =>
(orp
  (“ (val1 < val2) ”
  &&  “ (retval = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n ))
(orp
  (“ (val1 = val2) ”
  &&  “ (retval = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n ))
  (“ (val1 > val2) ”
  &&  “ (retval = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )))))
  F.
End mpn_cmp.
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
Module gmp_umul_ppmm.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32; u32; u32], void)%ctype
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) =>
  (((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)))
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) (_ : unit) =>
  (EX (w0_value: Z)  (w1_value: Z) ,
  “ (((w1_value * UINT_MOD ) + w0_value ) = (u * v )) ”
  &&  ((w0) # UInt  |-> w0_value)
  **  ((w1) # UInt  |-> w1_value)))
  F.
End gmp_umul_ppmm.
Module gmp_cmp.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (TT && emp ))
  (fun '((_ as a), (_ as b)) retval =>
(orp
  (“ (a < b) ”
  &&  “ (retval = (-1)) ”
  &&  emp)
(orp
  (“ (a = b) ”
  &&  “ (retval = 0) ”
  &&  emp)
  (“ (a > b) ”
  &&  “ (retval = 1) ”
  &&  emp))))
  F.
End gmp_cmp.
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
End Specs.

Module FnPtrSpec.
Module mpz_sgn.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End mpz_sgn.
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module mpn_mul_1.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_mul_1" ) ) Specs.mpn_mul_1.default.
End mpn_mul_1.
Module mpn_cmp4.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_cmp4" ) ) Specs.mpn_cmp4.default.
End mpn_cmp4.
Module mpn_cmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_cmp" ) ) Specs.mpn_cmp.default.
End mpn_cmp.
Module gmp_max.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_max" ) ) Specs.gmp_max.default.
End gmp_max.
Module gmp_abs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_abs" ) ) Specs.gmp_abs.default.
End gmp_abs.
Module gmp_umul_ppmm.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_umul_ppmm" ) ) Specs.gmp_umul_ppmm.default.
End gmp_umul_ppmm.
Module gmp_cmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_cmp" ) ) Specs.gmp_cmp.default.
End gmp_cmp.
Module gmp_free_limbs.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_free_limbs" ) ) Specs.gmp_free_limbs.default.
End gmp_free_limbs.
End FnPtrSpec.

(*----- Function gmp_abs -----*)

Definition gmp_abs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (INT_MIN < x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gmp_abs_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (x <> (INT_MIN)) ”
.

Definition gmp_abs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
).

Definition gmp_abs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  (x = (Zabs (x)))
.

Definition gmp_abs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
).

Definition gmp_abs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((-x) = (Zabs (x)))
.

(*----- Function gmp_max -----*)

Definition gmp_max_return_wit_1 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a > b)),
  TT && emp 
|--
  “ (a = (Z.max (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a > b)),
  TT && emp 
|--
  “ (a = (Z.max (a) (b))) ”
  &&  emp
).

Definition gmp_max_return_wit_1_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a > b)),
  (a = (Z.max (a) (b)))
.

Definition gmp_max_return_wit_2 :=
(
forall (a: Z) (b: Z)  (PreH1 : (a <= b)),
  TT && emp 
|--
  “ (b = (Z.max (a) (b))) ”
  &&  emp
) \/
(
forall (a: Z) (b: Z)  (PreH1 : (a <= b)),
  TT && emp 
|--
  “ (b = (Z.max (a) (b))) ”
  &&  emp
).

Definition gmp_max_return_wit_2_split_goal_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a <= b)),
  (b = (Z.max (a) (b)))
.

(*----- Function gmp_cmp -----*)

Definition gmp_cmp_safety_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a > b)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((1 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - 0 )) ”
.

Definition gmp_cmp_safety_wit_2 :=
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : (a <= b)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 1 )) ”
.

Definition gmp_cmp_safety_wit_3 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a <= b)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((0 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 0 )) ”
.

Definition gmp_cmp_safety_wit_4 :=
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : (a > b)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ False ”
.

Definition gmp_cmp_return_wit_1 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a <= b)),
  TT && emp 
|--
  “ (a = b) ”
  &&  “ ((0 - 0 ) = 0) ”
  &&  emp
.

Definition gmp_cmp_return_wit_2 :=
forall (a: Z) (b: Z)  (PreH1 : (a < b)) (PreH2 : (a <= b)),
  TT && emp 
|--
  “ (a < b) ”
  &&  “ ((0 - 1 ) = (-1)) ”
  &&  emp
.

Definition gmp_cmp_return_wit_3 :=
forall (a: Z) (b: Z)  (PreH1 : (a >= b)) (PreH2 : (a > b)),
  TT && emp 
|--
  “ (a > b) ”
  &&  “ ((1 - 0 ) = 1) ”
  &&  emp
.

(*----- Function mpn_cmp -----*)

Definition mpn_cmp_safety_wit_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l1 )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l2 )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition mpn_cmp_safety_wit_2 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  (UIntArray.full ap n l1 )
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  (UIntArray.full bp n l2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp_safety_wit_3 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((-1) <= n_2)) (PreH2 : (n_2 < n)) (PreH3 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH4 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH5 : ((last (l1) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l1 )) (PreH7 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH8 : ((last (l2) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l2 )),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_cmp_safety_wit_4 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp_safety_wit_5 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition mpn_cmp_safety_wit_6 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp_safety_wit_7 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ ((n_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n_2 - 1 )) ”
.

Definition mpn_cmp_safety_wit_8 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
  **  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp_safety_wit_9 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_cmp_entail_wit_1 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@sublist Z) (((n - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
) \/
(
forall (val1: Z) (val2: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  TT && emp 
|--
  “ (((@sublist Z) (((n - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (l2))) ”
  &&  emp
).

Definition mpn_cmp_entail_wit_1_split_goal_1 :=
forall (val1: Z) (val2: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z))  (PreH1 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH2 : ((last (l1) (1)) >= 1)) (PreH3 : (list_within_bound UINT_MOD l1 )) (PreH4 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH5 : ((last (l2) (1)) >= 1)) (PreH6 : (list_within_bound UINT_MOD l2 )) (PreH7 : (n = ((@Zlength Z) (l1)))) (PreH8 : (n = ((@Zlength Z) (l2)))) (PreH9 : (0 <= n)),
  (((@sublist Z) (((n - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n - 1 ) + 1 )) (n) (l2)))
.

Definition mpn_cmp_entail_wit_2 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ ((-1) <= (n_2 - 1 )) ”
  &&  “ ((n_2 - 1 ) < n) ”
  &&  “ (((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
) \/
(
forall (val1: Z) (val2: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )),
  TT && emp 
|--
  “ (((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l2))) ”
  &&  emp
).

Definition mpn_cmp_entail_wit_2_split_goal_1 :=
forall (val1: Z) (val2: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) = (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )),
  (((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l1)) = ((@sublist Z) (((n_2 - 1 ) + 1 )) (n) (l2)))
.

Definition mpn_cmp_return_wit_1 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (val1 = val2) ”
  &&  “ (0 = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (val1 = val2) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
).

Definition mpn_cmp_return_wit_1_split_goal_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (val1 = val2) ”
.

Definition mpn_cmp_return_wit_1_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 < 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
.

Definition mpn_cmp_return_wit_2 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 > val2) ”
  &&  “ (1 = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 > val2) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
).

Definition mpn_cmp_return_wit_2_split_goal_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 > val2) ”
.

Definition mpn_cmp_return_wit_2_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) > (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
.

Definition mpn_cmp_return_wit_3 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 < val2) ”
  &&  “ ((-1) = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 < val2) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
).

Definition mpn_cmp_return_wit_3_split_goal_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ (val1 < val2) ”
.

Definition mpn_cmp_return_wit_3_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <= (Znth n_2 l2 0))) (PreH2 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH3 : (n_2 >= 0)) (PreH4 : ((-1) <= n_2)) (PreH5 : (n_2 < n)) (PreH6 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH7 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH8 : ((last (l1) (1)) >= 1)) (PreH9 : (list_within_bound UINT_MOD l1 )) (PreH10 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH11 : ((last (l2) (1)) >= 1)) (PreH12 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
.

Definition mpn_cmp_partial_solve_wit_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z)  (PreH1 : (0 <= n)),
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
|--
  “ (0 <= n) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
.

Definition mpn_cmp_partial_solve_wit_2 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  (((ap + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth n_2 l1 0))
  **  (UIntArray.missing_i ap n_2 0 n l1 )
  **  (UIntArray.full bp n l2 )
.

Definition mpn_cmp_partial_solve_wit_3 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : (n_2 >= 0)) (PreH2 : ((-1) <= n_2)) (PreH3 : (n_2 < n)) (PreH4 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH5 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH6 : ((last (l1) (1)) >= 1)) (PreH7 : (list_within_bound UINT_MOD l1 )) (PreH8 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH9 : ((last (l2) (1)) >= 1)) (PreH10 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  (((bp + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth n_2 l2 0))
  **  (UIntArray.missing_i bp n_2 0 n l2 )
  **  (UIntArray.full ap n l1 )
.

Definition mpn_cmp_partial_solve_wit_4 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full bp n l2 )
  **  (UIntArray.full ap n l1 )
|--
  “ ((Znth n_2 l1 0) <> (Znth n_2 l2 0)) ”
  &&  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  (((ap + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth n_2 l1 0))
  **  (UIntArray.missing_i ap n_2 0 n l1 )
  **  (UIntArray.full bp n l2 )
.

Definition mpn_cmp_partial_solve_wit_5 :=
forall (val1: Z) (val2: Z) (ap: Z) (bp: Z) (n: Z) (l1: (@list Z)) (l2: (@list Z)) (n_2: Z)  (PreH1 : ((Znth n_2 l1 0) <> (Znth n_2 l2 0))) (PreH2 : (n_2 >= 0)) (PreH3 : ((-1) <= n_2)) (PreH4 : (n_2 < n)) (PreH5 : (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2)))) (PreH6 : ((list_to_Z (UINT_MOD) (l1)) = val1)) (PreH7 : ((last (l1) (1)) >= 1)) (PreH8 : (list_within_bound UINT_MOD l1 )) (PreH9 : ((list_to_Z (UINT_MOD) (l2)) = val2)) (PreH10 : ((last (l2) (1)) >= 1)) (PreH11 : (list_within_bound UINT_MOD l2 )),
  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
|--
  “ ((Znth n_2 l1 0) <> (Znth n_2 l2 0)) ”
  &&  “ (n_2 >= 0) ”
  &&  “ ((-1) <= n_2) ”
  &&  “ (n_2 < n) ”
  &&  “ (((@sublist Z) ((n_2 + 1 )) (n) (l1)) = ((@sublist Z) ((n_2 + 1 )) (n) (l2))) ”
  &&  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  (((bp + (n_2 * sizeof(UINT)))) # UInt  |-> (Znth n_2 l2 0))
  **  (UIntArray.missing_i bp n_2 0 n l2 )
  **  (UIntArray.full ap n l1 )
.

Definition mpn_cmp_which_implies_wit_1 :=
(
forall (val1: Z) (val2: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
) \/
(
forall (val1: Z) (val2: Z) (n: Z) (ap: Z) (bp: Z) ,
  (mpd_store_Z_compact UINT_MOD ap val1 n )
  **  (mpd_store_Z_compact UINT_MOD bp val2 n )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ ((list_to_Z (UINT_MOD) (l1)) = val1) ”
  &&  “ ((last (l1) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l1 ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l2)) = val2) ”
  &&  “ ((last (l2) (1)) >= 1) ”
  &&  “ (list_within_bound UINT_MOD l2 ) ”
  &&  “ (n = ((@Zlength Z) (l1))) ”
  &&  “ (n = ((@Zlength Z) (l2))) ”
  &&  (UIntArray.full ap n l1 )
  **  (UIntArray.full bp n l2 )
).

(*----- Function mpn_cmp4 -----*)

Definition mpn_cmp4_safety_wit_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition mpn_cmp4_safety_wit_2 :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp4_safety_wit_3 :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  ((( &( "ap" ) )) # Ptr  |-> ap)
  **  ((( &( "an" ) )) # Int  |-> an)
  **  ((( &( "bp" ) )) # Ptr  |-> bp)
  **  ((( &( "bn" ) )) # Int  |-> bn)
  **  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_cmp4_return_wit_1 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 < val2)) (PreH2 : (retval = (-1))) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  “ (val1 < val2) ”
  &&  “ (retval = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 < val2)) (PreH2 : (retval = (-1))) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
).

Definition mpn_cmp4_return_wit_1_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 < val2)) (PreH2 : (retval = (-1))) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
.

Definition mpn_cmp4_return_wit_2 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 = val2)) (PreH2 : (retval = 0)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  “ (val1 = val2) ”
  &&  “ (retval = 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 = val2)) (PreH2 : (retval = 0)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
).

Definition mpn_cmp4_return_wit_2_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 = val2)) (PreH2 : (retval = 0)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
.

Definition mpn_cmp4_return_wit_3 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 > val2)) (PreH2 : (retval = 1)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  “ (val1 > val2) ”
  &&  “ (retval = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 > val2)) (PreH2 : (retval = 1)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
).

Definition mpn_cmp4_return_wit_3_split_goal_spatial :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z) (retval: Z)  (PreH1 : (val1 > val2)) (PreH2 : (retval = 1)) (PreH3 : (an = bn)) (PreH4 : (an >= 0)) (PreH5 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
|--
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
.

Definition mpn_cmp4_return_wit_4 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (val1 < val2) ”
  &&  “ ((-1) = (-1)) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (an: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  TT && emp 
|--
  “ (val1 < val2) ”
  &&  emp
).

Definition mpn_cmp4_return_wit_4_split_goal_1 :=
forall (val1: Z) (val2: Z) (an: Z) (bn: Z)  (PreH1 : (an < bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (val1 < val2)
.

Definition mpn_cmp4_return_wit_5 :=
(
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (val1 > val2) ”
  &&  “ (1 = 1) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
) \/
(
forall (val1: Z) (val2: Z) (an: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  TT && emp 
|--
  “ (val1 > val2) ”
  &&  emp
).

Definition mpn_cmp4_return_wit_5_split_goal_1 :=
forall (val1: Z) (val2: Z) (an: Z) (bn: Z)  (PreH1 : (an >= bn)) (PreH2 : (an <> bn)) (PreH3 : (an >= 0)) (PreH4 : (bn >= 0)),
  (val1 > val2)
.

Definition mpn_cmp4_partial_solve_wit_1 :=
forall (val1: Z) (val2: Z) (ap: Z) (an: Z) (bp: Z) (bn: Z)  (PreH1 : (an = bn)) (PreH2 : (an >= 0)) (PreH3 : (bn >= 0)),
  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 bn )
|--
  “ (0 <= an) ”
  &&  “ (an = bn) ”
  &&  “ (an >= 0) ”
  &&  “ (bn >= 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ap val1 an )
  **  (mpd_store_Z_compact UINT_MOD bp val2 an )
.

(*----- Function gmp_umul_ppmm -----*)

Definition gmp_umul_ppmm_safety_wit_1 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (65535 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65535) ”
.

Definition gmp_umul_ppmm_safety_wit_2 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_3 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_4 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (65535 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65535) ”
.

Definition gmp_umul_ppmm_safety_wit_5 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_6 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_7 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_8 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= v)) (PreH2 : (v <= UINT_MAX)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (u >= 0)) (PreH8 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_9 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (65536 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65536) ”
.

Definition gmp_umul_ppmm_safety_wit_10 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_11 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_12 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_13 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_14 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_15 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_16 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (65535 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65535) ”
.

Definition gmp_umul_ppmm_safety_wit_17 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (16 <= 31) ”
  &&  “ (0 <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_18 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (16 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 16) ”
.

Definition gmp_umul_ppmm_safety_wit_19 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |-> (Z.shiftr v 16))
  **  ((( &( "__uh" ) )) # UInt  |-> (Z.shiftr u 16))
  **  ((( &( "__vl" ) )) # UInt  |-> (Z.land v 65535))
  **  ((( &( "__ul" ) )) # UInt  |-> (Z.land u 65535))
  **  ((( &( "__x3" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)))
  **  ((( &( "__x2" ) )) # UInt  |-> (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))
  **  ((( &( "__x1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)))
  **  ((( &( "__x0" ) )) # UInt  |-> (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)))
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  “ (65535 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65535) ”
.

Definition gmp_umul_ppmm_entail_wit_1 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z) ,
  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "v" ) )) # UInt  |-> v)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (u >= 0) ”
  &&  “ (v >= 0) ”
  &&  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((( &( "v" ) )) # UInt  |-> v)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
.

Definition gmp_umul_ppmm_entail_wit_2 :=
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : (0 <= u)) (PreH2 : (u <= UINT_MAX)) (PreH3 : (u <= UINT_MAX)) (PreH4 : (v <= UINT_MAX)) (PreH5 : (u >= 0)) (PreH6 : (v >= 0)),
  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((( &( "v" ) )) # UInt  |-> v)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
|--
  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (u >= 0) ”
  &&  “ (v >= 0) ”
  &&  ((( &( "v" ) )) # UInt  |-> v)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "__v" ) )) # UInt  |-> v)
  **  ((( &( "__u" ) )) # UInt  |-> u)
  **  ((( &( "__vh" ) )) # UInt  |->_)
  **  ((( &( "__uh" ) )) # UInt  |->_)
  **  ((( &( "__vl" ) )) # UInt  |->_)
  **  ((( &( "__ul" ) )) # UInt  |->_)
  **  ((( &( "__x3" ) )) # UInt  |->_)
  **  ((( &( "__x2" ) )) # UInt  |->_)
  **  ((( &( "__x1" ) )) # UInt  |->_)
  **  ((( &( "__x0" ) )) # UInt  |->_)
  **  ((( &( "w0" ) )) # Ptr  |-> w0)
  **  ((( &( "w1" ) )) # Ptr  |-> w1)
  **  ((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)
.

Definition gmp_umul_ppmm_return_wit_1 :=
(
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((w0) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)))
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  EX (w0_value: Z)  (w1_value: Z) ,
  “ (((w1_value * UINT_MOD ) + w0_value ) = (u * v )) ”
  &&  ((w0) # UInt  |-> w0_value)
  **  ((w1) # UInt  |-> w1_value)
) \/
(
forall (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  TT && emp 
|--
  “ ((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)) ) = (u * v )) ”
  &&  emp
).

Definition gmp_umul_ppmm_return_wit_1_split_goal_1 :=
forall (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) < (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + 65536 )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)) ) = (u * v ))
.

Definition gmp_umul_ppmm_return_wit_2 :=
(
forall (w0: Z) (w1: Z) (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((w0) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)))
  **  ((w1) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)))
|--
  EX (w0_value: Z)  (w1_value: Z) ,
  “ (((w1_value * UINT_MOD ) + w0_value ) = (u * v )) ”
  &&  ((w0) # UInt  |-> w0_value)
  **  ((w1) # UInt  |-> w1_value)
) \/
(
forall (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  TT && emp 
|--
  “ ((((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)) ) = (u * v )) ”
  &&  emp
).

Definition gmp_umul_ppmm_return_wit_2_split_goal_1 :=
forall (u: Z) (v: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) >= (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)))) (PreH2 : (0 <= v)) (PreH3 : (v <= UINT_MAX)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (u >= 0)) (PreH9 : (v >= 0)),
  ((((unsigned_last_nbits (((unsigned_last_nbits (((Z.shiftr u 16) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16) )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((Z.shiftl (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((Z.land u 65535) * (Z.shiftr v 16) )) (32)) + (Z.shiftr (unsigned_last_nbits (((Z.land u 65535) * (Z.land v 65535) )) (32)) 16) )) (32)) + (unsigned_last_nbits (((Z.shiftr u 16) * (Z.land v 65535) )) (32)) )) (32)) 16)) (32)) + (Z.land ((Z.land u 65535) * (Z.land v 65535) ) 65535) )) (32)) ) = (u * v ))
.

(*----- Function mpn_mul_1 -----*)

Definition mpn_mul_1_safety_wit_1 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "cl" ) )) # UInt  |->_)
  **  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_mul_1_safety_wit_2 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  ((( &( "cl" ) )) # UInt  |->_)
  **  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_mul_1_safety_wit_3 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (0 + hpl ))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_mul_1_safety_wit_4 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (0 + hpl ))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_mul_1_safety_wit_5 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (unsigned_last_nbits ((1 + hpl )) (32)))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition mpn_mul_1_safety_wit_6 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> (unsigned_last_nbits ((1 + hpl )) (32)))
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_mul_1_entail_wit_1 :=
(
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.undef_full rp n )
|--
  EX (l_rp: (@list Z)) ,
  “ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l)))) * vl )) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 0 l_rp )
  **  (UIntArray.undef_seg rp 0 n )
) \/
(
forall (l: (@list Z)) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l)))) * vl )) ”
  &&  “ (list_within_bound UINT_MOD (@nil Z) ) ”
  &&  emp
).

Definition mpn_mul_1_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  (((list_to_Z (UINT_MOD) ((@nil Z))) + (0 * (Z.pow (UINT_MOD) (0)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (0) (l)))) * vl ))
.

Definition mpn_mul_1_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (vl: Z)  (PreH1 : (n > 0)) (PreH2 : (n <= INT_MAX)) (PreH3 : (0 <= vl)) (PreH4 : (vl <= UINT_MAX)) (PreH5 : (((@Zlength Z) (l)) = n)) (PreH6 : (list_within_bound UINT_MOD l )),
  (list_within_bound UINT_MOD (@nil Z) )
.

Definition mpn_mul_1_entail_wit_2 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl ))) (PreH2 : (i < n)) (PreH3 : (0 < n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (0 <= vl)) (PreH6 : (vl <= UINT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= cl)) (PreH10 : (cl <= UINT_MAX)) (PreH11 : (list_within_bound UINT_MOD l )) (PreH12 : (list_within_bound UINT_MOD l_rp )) (PreH13 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))),
  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  (UIntArray.full up n l )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ ((Znth i l 0) <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ ((Znth i l 0) >= 0) ”
  &&  “ (cl >= 0) ”
  &&  “ (vl >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl )) ”
  &&  “ (i < n) ”
  &&  “ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  (UIntArray.full up n l )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_mul_1_entail_wit_3 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w0_value)) (PreH2 : (w0_value <= UINT_MAX)) (PreH3 : ((Znth i l 0) <= UINT_MAX)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : ((Znth i l 0) >= 0)) (PreH6 : (cl >= 0)) (PreH7 : (vl >= 0)) (PreH8 : (w1_value >= 0)) (PreH9 : (i <= INT_MAX)) (PreH10 : (i >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl ))) (PreH13 : (i < n)) (PreH14 : (0 < n)) (PreH15 : (n <= INT_MAX)) (PreH16 : (0 <= vl)) (PreH17 : (vl <= UINT_MAX)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= cl)) (PreH21 : (cl <= UINT_MAX)) (PreH22 : (list_within_bound UINT_MOD l )) (PreH23 : (list_within_bound UINT_MOD l_rp )) (PreH24 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))),
  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  (UIntArray.full up n l )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ ((Znth i l 0) <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ ((Znth i l 0) >= 0) ”
  &&  “ (cl >= 0) ”
  &&  “ (vl >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl )) ”
  &&  “ (i < n) ”
  &&  “ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  ((( &( "hpl" ) )) # UInt  |-> w1_value)
  **  ((( &( "lpl" ) )) # UInt  |-> w0_value)
  **  (UIntArray.full up n l )
  **  ((( &( "rp" ) )) # Ptr  |-> rp)
  **  ((( &( "up" ) )) # Ptr  |-> up)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "vl" ) )) # UInt  |-> vl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cl" ) )) # UInt  |-> cl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_mul_1_entail_wit_4 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w1_value)) (PreH2 : (w1_value <= UINT_MAX)) (PreH3 : (w0_value >= 0)) (PreH4 : (0 <= w0_value)) (PreH5 : (w0_value <= UINT_MAX)) (PreH6 : ((Znth i l 0) <= UINT_MAX)) (PreH7 : (w1_value <= UINT_MAX)) (PreH8 : ((Znth i l 0) >= 0)) (PreH9 : (cl >= 0)) (PreH10 : (vl >= 0)) (PreH11 : (w1_value >= 0)) (PreH12 : (i <= INT_MAX)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl ))) (PreH16 : (i < n)) (PreH17 : (0 < n)) (PreH18 : (n <= INT_MAX)) (PreH19 : (0 <= vl)) (PreH20 : (vl <= UINT_MAX)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= cl)) (PreH24 : (cl <= UINT_MAX)) (PreH25 : (list_within_bound UINT_MOD l )) (PreH26 : (list_within_bound UINT_MOD l_rp )) (PreH27 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))),
  (UIntArray.full up n l )
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  EX (l_rp_2: (@list Z)) ,
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l_rp_2 ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp_2)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = ((Znth i l 0) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp_2 )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_mul_1_entail_wit_5_1 :=
(
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  EX (l_rp_2: (@list Z)) ,
  “ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (0 + hpl )) ”
  &&  “ ((0 + hpl ) <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD l_rp_2 ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp_2)) + ((0 + hpl ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) * vl )) ”
  &&  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 (i + 1 ) l_rp_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))))) + ((0 + hpl ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) * vl )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) ) ”
  &&  emp
).

Definition mpn_mul_1_entail_wit_5_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))))) + ((0 + hpl ) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) * vl ))
.

Definition mpn_mul_1_entail_wit_5_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (list_within_bound UINT_MOD ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
.

Definition mpn_mul_1_entail_wit_5_2 :=
(
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.seg rp 0 (i + 1 ) ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  ((( &( "lpl" ) )) # UInt  |-> (unsigned_last_nbits ((lpl + cl )) (32)))
  **  ((( &( "hpl" ) )) # UInt  |-> hpl)
  **  ((( &( "ul" ) )) # UInt  |-> (Znth i l 0))
  **  (UIntArray.full up n l )
|--
  EX (l_rp_2: (@list Z)) ,
  “ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (unsigned_last_nbits ((1 + hpl )) (32))) ”
  &&  “ ((unsigned_last_nbits ((1 + hpl )) (32)) <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD l_rp_2 ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp_2)) + ((unsigned_last_nbits ((1 + hpl )) (32)) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) * vl )) ”
  &&  ((( &( "ul" ) )) # UInt  |->_)
  **  ((( &( "lpl" ) )) # UInt  |->_)
  **  ((( &( "hpl" ) )) # UInt  |->_)
  **  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 (i + 1 ) l_rp_2 )
  **  (UIntArray.undef_seg rp (i + 1 ) n )
) \/
(
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))))) + ((unsigned_last_nbits ((1 + hpl )) (32)) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) * vl )) ”
  &&  “ (list_within_bound UINT_MOD ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) ) ”
  &&  “ ((unsigned_last_nbits ((1 + hpl )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((1 + hpl )) (32))) ”
  &&  emp
).

Definition mpn_mul_1_entail_wit_5_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (((list_to_Z (UINT_MOD) (((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))))) + ((unsigned_last_nbits ((1 + hpl )) (32)) * (Z.pow (UINT_MOD) ((i + 1 ))) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) ((i + 1 )) (l)))) * vl ))
.

Definition mpn_mul_1_entail_wit_5_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (list_within_bound UINT_MOD ((@app Z) (l_rp) (((@cons Z) ((unsigned_last_nbits ((lpl + cl )) (32))) ((@nil Z))))) )
.

Definition mpn_mul_1_entail_wit_5_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  ((unsigned_last_nbits ((1 + hpl )) (32)) <= UINT_MAX)
.

Definition mpn_mul_1_entail_wit_5_2_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (0 <= (unsigned_last_nbits ((1 + hpl )) (32)))
.

Definition mpn_mul_1_return_wit_1 :=
(
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= vl)) (PreH5 : (vl <= UINT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cl)) (PreH9 : (cl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  EX (l': (@list Z))  (val': Z) ,
  “ (((@Zlength Z) (l')) = n) ”
  &&  “ (list_within_bound UINT_MOD l' ) ”
  &&  “ ((list_to_Z (UINT_MOD) (l')) = val') ”
  &&  “ ((val' + (cl * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl )) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.full rp n l' )
) \/
(
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= vl)) (PreH5 : (vl <= UINT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cl)) (PreH9 : (cl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))),
  TT && emp 
|--
  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl )) ”
  &&  “ (((@Zlength Z) (l_rp)) = n) ”
  &&  emp
).

Definition mpn_mul_1_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= vl)) (PreH5 : (vl <= UINT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cl)) (PreH9 : (cl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))),
  (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (n)) ) ) = ((list_to_Z (UINT_MOD) (l)) * vl ))
.

Definition mpn_mul_1_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i >= n)) (PreH2 : (0 < n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= vl)) (PreH5 : (vl <= UINT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cl)) (PreH9 : (cl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))),
  (((@Zlength Z) (l_rp)) = n)
.

Definition mpn_mul_1_partial_solve_wit_1 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= vl)) (PreH5 : (vl <= UINT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cl)) (PreH9 : (cl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (i < n) ”
  &&  “ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  (((up + (i * sizeof(UINT)))) # UInt  |-> (Znth i l 0))
  **  (UIntArray.missing_i up i 0 n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_mul_1_partial_solve_wit_2 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z)  (PreH1 : (i < n)) (PreH2 : (0 < n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (0 <= vl)) (PreH5 : (vl <= UINT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= cl)) (PreH9 : (cl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l )) (PreH11 : (list_within_bound UINT_MOD l_rp )) (PreH12 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ (i < n) ”
  &&  “ (0 < n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
.

Definition mpn_mul_1_partial_solve_wit_3 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits ((lpl + cl )) (32)) >= cl) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
.

Definition mpn_mul_1_partial_solve_wit_4 :=
forall (l: (@list Z)) (rp: Z) (up: Z) (n: Z) (vl: Z) (l_rp: (@list Z)) (i: Z) (cl: Z) (lpl: Z) (hpl: Z)  (PreH1 : ((unsigned_last_nbits ((lpl + cl )) (32)) < cl)) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (0 <= cl)) (PreH5 : (cl <= UINT_MAX)) (PreH6 : (0 <= lpl)) (PreH7 : (lpl <= UINT_MAX)) (PreH8 : (0 <= hpl)) (PreH9 : (hpl <= UINT_MAX)) (PreH10 : (list_within_bound UINT_MOD l_rp )) (PreH11 : (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl ))) (PreH12 : (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl ))) (PreH13 : (n > 0)) (PreH14 : (n <= INT_MAX)) (PreH15 : (0 <= vl)) (PreH16 : (vl <= UINT_MAX)) (PreH17 : (list_within_bound UINT_MOD l )),
  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
  **  (UIntArray.undef_seg rp i n )
|--
  “ ((unsigned_last_nbits ((lpl + cl )) (32)) < cl) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= cl) ”
  &&  “ (cl <= UINT_MAX) ”
  &&  “ (0 <= lpl) ”
  &&  “ (lpl <= UINT_MAX) ”
  &&  “ (0 <= hpl) ”
  &&  “ (hpl <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l_rp ) ”
  &&  “ (((list_to_Z (UINT_MOD) (l_rp)) + (cl * (Z.pow (UINT_MOD) (i)) ) ) = ((list_to_Z (UINT_MOD) (((@sublist Z) (0) (i) (l)))) * vl )) ”
  &&  “ (((hpl * UINT_MOD ) + lpl ) = ((Znth i l 0) * vl )) ”
  &&  “ (n > 0) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= vl) ”
  &&  “ (vl <= UINT_MAX) ”
  &&  “ (list_within_bound UINT_MOD l ) ”
  &&  (((rp + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg rp (i + 1 ) n )
  **  (UIntArray.full up n l )
  **  (UIntArray.seg rp 0 i l_rp )
.

(*----- Function mpz_clear -----*)

Definition mpz_clear_return_wit_1 :=
forall (n: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap <> 0)),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
|--
  EX (size_2: Z)  (cap_2: Z)  (ptr_2: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
.

Definition mpz_clear_return_wit_2 :=
(
forall (n: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap = 0)),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
|--
  EX (size_2: Z)  (cap_2: Z)  (ptr_2: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap_2)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr_2)
) \/
(
forall (n: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap = 0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
|--
  TT && emp 
).

Definition mpz_clear_return_wit_2_split_goal_spatial :=
forall (n: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap = 0)),
  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
|--
  TT && emp 
.

Definition mpz_clear_partial_solve_wit_1 :=
forall (n: Z) (r: Z) ,
  (store_Z r n )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
.

Definition mpz_clear_partial_solve_wit_2 :=
forall (n: Z) (r: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)) (PreH3 : (cap <> 0)),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
|--
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  “ (cap <> 0) ”
  &&  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
.

(*----- Function mpz_sgn -----*)

Definition mpz_sgn_safety_wit_1 :=
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((( &( "u" ) )) # Ptr  |-> u)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_sgn_return_wit_1 :=
(
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size < 0)) (PreH2 : (retval = (-1))) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (n < 0) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z u n )
) \/
(
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size < 0)) (PreH2 : (retval = (-1))) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (n < 0) ”
  &&  emp
).

Definition mpz_sgn_return_wit_1_split_goal_1 :=
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size < 0)) (PreH2 : (retval = (-1))) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  (n < 0)
.

Definition mpz_sgn_return_wit_2 :=
(
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size = 0)) (PreH2 : (retval = 0)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (n = 0) ”
  &&  “ (retval = 0) ”
  &&  (store_Z u n )
) \/
(
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size = 0)) (PreH2 : (retval = 0)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (n = 0) ”
  &&  emp
).

Definition mpz_sgn_return_wit_2_split_goal_1 :=
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size = 0)) (PreH2 : (retval = 0)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  (n = 0)
.

Definition mpz_sgn_return_wit_3 :=
(
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size > 0)) (PreH2 : (retval = 1)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (n > 0) ”
  &&  “ (retval = 1) ”
  &&  (store_Z u n )
) \/
(
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size > 0)) (PreH2 : (retval = 1)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  TT && emp 
|--
  “ (n > 0) ”
  &&  emp
).

Definition mpz_sgn_return_wit_3_split_goal_1 :=
forall (n: Z) (size: Z) (cap: Z) (retval: Z)  (PreH1 : (size > 0)) (PreH2 : (retval = 1)) (PreH3 : (same_sign n size )) (PreH4 : ((Zabs (size)) <= cap)),
  (n > 0)
.

Definition mpz_sgn_partial_solve_wit_1 :=
forall (n: Z) (u: Z) ,
  (store_Z u n )
|--
  EX (ptr: Z)  (size: Z)  (cap: Z) ,
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Definition mpz_sgn_partial_solve_wit_2 :=
forall (n: Z) (u: Z) (ptr: Z) (size: Z) (cap: Z)  (PreH1 : (same_sign n size )) (PreH2 : ((Zabs (size)) <= cap)),
  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
|--
  “ (same_sign n size ) ”
  &&  “ ((Zabs (size)) <= cap) ”
  &&  ((&((u)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  (UIntArray.undef_seg ptr (Zabs (size)) cap )
  **  (mpd_store_Z_compact UINT_MOD ptr (Zabs (n)) (Zabs (size)) )
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((&((u)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_gmp_abs_safety_wit_1 : gmp_abs_safety_wit_1.
Axiom proof_of_gmp_abs_safety_wit_2 : gmp_abs_safety_wit_2.
Axiom proof_of_gmp_abs_return_wit_1 : gmp_abs_return_wit_1.
Axiom proof_of_gmp_abs_return_wit_2 : gmp_abs_return_wit_2.
Axiom proof_of_gmp_max_return_wit_1 : gmp_max_return_wit_1.
Axiom proof_of_gmp_max_return_wit_2 : gmp_max_return_wit_2.
Axiom proof_of_gmp_cmp_safety_wit_1 : gmp_cmp_safety_wit_1.
Axiom proof_of_gmp_cmp_safety_wit_2 : gmp_cmp_safety_wit_2.
Axiom proof_of_gmp_cmp_safety_wit_3 : gmp_cmp_safety_wit_3.
Axiom proof_of_gmp_cmp_safety_wit_4 : gmp_cmp_safety_wit_4.
Axiom proof_of_gmp_cmp_return_wit_1 : gmp_cmp_return_wit_1.
Axiom proof_of_gmp_cmp_return_wit_2 : gmp_cmp_return_wit_2.
Axiom proof_of_gmp_cmp_return_wit_3 : gmp_cmp_return_wit_3.
Axiom proof_of_mpn_cmp_safety_wit_1 : mpn_cmp_safety_wit_1.
Axiom proof_of_mpn_cmp_safety_wit_2 : mpn_cmp_safety_wit_2.
Axiom proof_of_mpn_cmp_safety_wit_3 : mpn_cmp_safety_wit_3.
Axiom proof_of_mpn_cmp_safety_wit_4 : mpn_cmp_safety_wit_4.
Axiom proof_of_mpn_cmp_safety_wit_5 : mpn_cmp_safety_wit_5.
Axiom proof_of_mpn_cmp_safety_wit_6 : mpn_cmp_safety_wit_6.
Axiom proof_of_mpn_cmp_safety_wit_7 : mpn_cmp_safety_wit_7.
Axiom proof_of_mpn_cmp_safety_wit_8 : mpn_cmp_safety_wit_8.
Axiom proof_of_mpn_cmp_safety_wit_9 : mpn_cmp_safety_wit_9.
Axiom proof_of_mpn_cmp_entail_wit_1 : mpn_cmp_entail_wit_1.
Axiom proof_of_mpn_cmp_entail_wit_2 : mpn_cmp_entail_wit_2.
Axiom proof_of_mpn_cmp_return_wit_1 : mpn_cmp_return_wit_1.
Axiom proof_of_mpn_cmp_return_wit_2 : mpn_cmp_return_wit_2.
Axiom proof_of_mpn_cmp_return_wit_3 : mpn_cmp_return_wit_3.
Axiom proof_of_mpn_cmp_partial_solve_wit_1 : mpn_cmp_partial_solve_wit_1.
Axiom proof_of_mpn_cmp_partial_solve_wit_2 : mpn_cmp_partial_solve_wit_2.
Axiom proof_of_mpn_cmp_partial_solve_wit_3 : mpn_cmp_partial_solve_wit_3.
Axiom proof_of_mpn_cmp_partial_solve_wit_4 : mpn_cmp_partial_solve_wit_4.
Axiom proof_of_mpn_cmp_partial_solve_wit_5 : mpn_cmp_partial_solve_wit_5.
Axiom proof_of_mpn_cmp_which_implies_wit_1 : mpn_cmp_which_implies_wit_1.
Axiom proof_of_mpn_cmp4_safety_wit_1 : mpn_cmp4_safety_wit_1.
Axiom proof_of_mpn_cmp4_safety_wit_2 : mpn_cmp4_safety_wit_2.
Axiom proof_of_mpn_cmp4_safety_wit_3 : mpn_cmp4_safety_wit_3.
Axiom proof_of_mpn_cmp4_return_wit_1 : mpn_cmp4_return_wit_1.
Axiom proof_of_mpn_cmp4_return_wit_2 : mpn_cmp4_return_wit_2.
Axiom proof_of_mpn_cmp4_return_wit_3 : mpn_cmp4_return_wit_3.
Axiom proof_of_mpn_cmp4_return_wit_4 : mpn_cmp4_return_wit_4.
Axiom proof_of_mpn_cmp4_return_wit_5 : mpn_cmp4_return_wit_5.
Axiom proof_of_mpn_cmp4_partial_solve_wit_1 : mpn_cmp4_partial_solve_wit_1.
Axiom proof_of_gmp_umul_ppmm_safety_wit_1 : gmp_umul_ppmm_safety_wit_1.
Axiom proof_of_gmp_umul_ppmm_safety_wit_2 : gmp_umul_ppmm_safety_wit_2.
Axiom proof_of_gmp_umul_ppmm_safety_wit_3 : gmp_umul_ppmm_safety_wit_3.
Axiom proof_of_gmp_umul_ppmm_safety_wit_4 : gmp_umul_ppmm_safety_wit_4.
Axiom proof_of_gmp_umul_ppmm_safety_wit_5 : gmp_umul_ppmm_safety_wit_5.
Axiom proof_of_gmp_umul_ppmm_safety_wit_6 : gmp_umul_ppmm_safety_wit_6.
Axiom proof_of_gmp_umul_ppmm_safety_wit_7 : gmp_umul_ppmm_safety_wit_7.
Axiom proof_of_gmp_umul_ppmm_safety_wit_8 : gmp_umul_ppmm_safety_wit_8.
Axiom proof_of_gmp_umul_ppmm_safety_wit_9 : gmp_umul_ppmm_safety_wit_9.
Axiom proof_of_gmp_umul_ppmm_safety_wit_10 : gmp_umul_ppmm_safety_wit_10.
Axiom proof_of_gmp_umul_ppmm_safety_wit_11 : gmp_umul_ppmm_safety_wit_11.
Axiom proof_of_gmp_umul_ppmm_safety_wit_12 : gmp_umul_ppmm_safety_wit_12.
Axiom proof_of_gmp_umul_ppmm_safety_wit_13 : gmp_umul_ppmm_safety_wit_13.
Axiom proof_of_gmp_umul_ppmm_safety_wit_14 : gmp_umul_ppmm_safety_wit_14.
Axiom proof_of_gmp_umul_ppmm_safety_wit_15 : gmp_umul_ppmm_safety_wit_15.
Axiom proof_of_gmp_umul_ppmm_safety_wit_16 : gmp_umul_ppmm_safety_wit_16.
Axiom proof_of_gmp_umul_ppmm_safety_wit_17 : gmp_umul_ppmm_safety_wit_17.
Axiom proof_of_gmp_umul_ppmm_safety_wit_18 : gmp_umul_ppmm_safety_wit_18.
Axiom proof_of_gmp_umul_ppmm_safety_wit_19 : gmp_umul_ppmm_safety_wit_19.
Axiom proof_of_gmp_umul_ppmm_entail_wit_1 : gmp_umul_ppmm_entail_wit_1.
Axiom proof_of_gmp_umul_ppmm_entail_wit_2 : gmp_umul_ppmm_entail_wit_2.
Axiom proof_of_gmp_umul_ppmm_return_wit_1 : gmp_umul_ppmm_return_wit_1.
Axiom proof_of_gmp_umul_ppmm_return_wit_2 : gmp_umul_ppmm_return_wit_2.
Axiom proof_of_mpn_mul_1_safety_wit_1 : mpn_mul_1_safety_wit_1.
Axiom proof_of_mpn_mul_1_safety_wit_2 : mpn_mul_1_safety_wit_2.
Axiom proof_of_mpn_mul_1_safety_wit_3 : mpn_mul_1_safety_wit_3.
Axiom proof_of_mpn_mul_1_safety_wit_4 : mpn_mul_1_safety_wit_4.
Axiom proof_of_mpn_mul_1_safety_wit_5 : mpn_mul_1_safety_wit_5.
Axiom proof_of_mpn_mul_1_safety_wit_6 : mpn_mul_1_safety_wit_6.
Axiom proof_of_mpn_mul_1_entail_wit_1 : mpn_mul_1_entail_wit_1.
Axiom proof_of_mpn_mul_1_entail_wit_2 : mpn_mul_1_entail_wit_2.
Axiom proof_of_mpn_mul_1_entail_wit_3 : mpn_mul_1_entail_wit_3.
Axiom proof_of_mpn_mul_1_entail_wit_4 : mpn_mul_1_entail_wit_4.
Axiom proof_of_mpn_mul_1_entail_wit_5_1 : mpn_mul_1_entail_wit_5_1.
Axiom proof_of_mpn_mul_1_entail_wit_5_2 : mpn_mul_1_entail_wit_5_2.
Axiom proof_of_mpn_mul_1_return_wit_1 : mpn_mul_1_return_wit_1.
Axiom proof_of_mpn_mul_1_partial_solve_wit_1 : mpn_mul_1_partial_solve_wit_1.
Axiom proof_of_mpn_mul_1_partial_solve_wit_2 : mpn_mul_1_partial_solve_wit_2.
Axiom proof_of_mpn_mul_1_partial_solve_wit_3 : mpn_mul_1_partial_solve_wit_3.
Axiom proof_of_mpn_mul_1_partial_solve_wit_4 : mpn_mul_1_partial_solve_wit_4.
Axiom proof_of_mpz_clear_return_wit_1 : mpz_clear_return_wit_1.
Axiom proof_of_mpz_clear_return_wit_2 : mpz_clear_return_wit_2.
Axiom proof_of_mpz_clear_partial_solve_wit_1 : mpz_clear_partial_solve_wit_1.
Axiom proof_of_mpz_clear_partial_solve_wit_2 : mpz_clear_partial_solve_wit_2.
Axiom proof_of_mpz_sgn_safety_wit_1 : mpz_sgn_safety_wit_1.
Axiom proof_of_mpz_sgn_return_wit_1 : mpz_sgn_return_wit_1.
Axiom proof_of_mpz_sgn_return_wit_2 : mpz_sgn_return_wit_2.
Axiom proof_of_mpz_sgn_return_wit_3 : mpz_sgn_return_wit_3.
Axiom proof_of_mpz_sgn_partial_solve_wit_1 : mpz_sgn_partial_solve_wit_1.
Axiom proof_of_mpz_sgn_partial_solve_wit_2 : mpz_sgn_partial_solve_wit_2.

End VC_Correct.
