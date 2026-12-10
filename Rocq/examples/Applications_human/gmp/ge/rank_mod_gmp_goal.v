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

Module Specs.
Module rank_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (M0: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as n), ((_ as p), (_ as aug))) =>
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), (_ as aug))) retval =>
  (EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 retval M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End rank_mod_gmp.
Module row_elim_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
ALL (zfactor: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as pivot), ((_ as target), (_ as factor)))))) =>
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as pivot), ((_ as target), (_ as factor)))))) (_ : unit) =>
  (EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End row_elim_mod_gmp.
Module row_scale_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
ALL (zinv: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row), (_ as inv))))) =>
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row), (_ as inv))))) (_ : unit) =>
  (EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End row_scale_mod_gmp.
Module col_swap_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as c1), (_ as c2))))) =>
  (“ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as c1), (_ as c2))))) (_ : unit) =>
  (EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End col_swap_mod_gmp.
Module row_swap_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as r1), (_ as r2))))) =>
  (“ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= r1) ”
  &&  “ (r1 < n) ”
  &&  “ (0 <= r2) ”
  &&  “ (r2 < n) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as r1), (_ as r2))))) (_ : unit) =>
  (EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_swap (M) (r1) (r2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End row_swap_mod_gmp.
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
Module rank_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "rank_mod_gmp" ) ) Specs.rank_mod_gmp.low_level_spec.
End rank_mod_gmp.
Module row_elim_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_elim_mod_gmp" ) ) Specs.row_elim_mod_gmp.low_level_spec.
End row_elim_mod_gmp.
Module row_scale_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_scale_mod_gmp" ) ) Specs.row_scale_mod_gmp.low_level_spec.
End row_scale_mod_gmp.
Module col_swap_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "col_swap_mod_gmp" ) ) Specs.col_swap_mod_gmp.low_level_spec.
End col_swap_mod_gmp.
Module row_swap_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_swap_mod_gmp" ) ) Specs.row_swap_mod_gmp.low_level_spec.
End row_swap_mod_gmp.
Module mod_inv_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_inv_gmp" ) ) Specs.mod_inv_gmp.low_level_spec.
End mod_inv_gmp.
Module mpz_sgn.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End mpz_sgn.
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

(*----- Function rank_mod_gmp -----*)

Definition rank_mod_gmp_safety_wit_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (2 <= zp)) (PreH6 : (prime zp )) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (rep_matrix l n (n + 1 ) M0 )) (PreH10 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition rank_mod_gmp_safety_wit_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (2 <= zp)) (PreH6 : (prime zp )) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (rep_matrix l n (n + 1 ) M0 )) (PreH10 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_safety_wit_3 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (2 <= zp)) (PreH6 : (prime zp )) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (rep_matrix l n (n + 1 ) M0 )) (PreH10 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_4 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lcur n cols M )) (PreH19 : (rank_inv_mod zp n k M0 M )),
  ((( &( "found" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |-> k)
  **  ((( &( "col" ) )) # Int  |-> k)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_5 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (0 <= ((pivot * cols ) + col ))) (PreH23 : (((pivot * cols ) + col ) < (n * cols ))) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 1)) (PreH33 : (k <= pivot)) (PreH34 : (pivot < n)) (PreH35 : (k <= col)) (PreH36 : (col < n)) (PreH37 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_6 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (col >= n)) (PreH23 : (INT_MIN <= (pivot * cols ))) (PreH24 : ((pivot * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH26 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur n cols M )) (PreH30 : (rank_inv_mod zp n k M0 M )) (PreH31 : (found = 1)) (PreH32 : (k <= pivot)) (PreH33 : (pivot < n)) (PreH34 : (k <= col)) (PreH35 : (col < n)) (PreH36 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_7 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (col >= n)) (PreH23 : (INT_MIN <= (pivot * cols ))) (PreH24 : ((pivot * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH26 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur n cols M )) (PreH30 : (rank_inv_mod zp n k M0 M )) (PreH31 : (found = 1)) (PreH32 : (k <= pivot)) (PreH33 : (pivot < n)) (PreH34 : (k <= col)) (PreH35 : (col < n)) (PreH36 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_8 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (pivot >= n)) (PreH23 : (INT_MIN <= (pivot * cols ))) (PreH24 : ((pivot * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH26 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur n cols M )) (PreH30 : (rank_inv_mod zp n k M0 M )) (PreH31 : (found = 0)) (PreH32 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_9 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (pivot >= n)) (PreH23 : (INT_MIN <= (pivot * cols ))) (PreH24 : ((pivot * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH26 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur n cols M )) (PreH30 : (rank_inv_mod zp n k M0 M )) (PreH31 : (found = 1)) (PreH32 : (k <= pivot)) (PreH33 : (pivot < n)) (PreH34 : (k <= col)) (PreH35 : (col < n)) (PreH36 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_10 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (pivot >= n)) (PreH23 : (INT_MIN <= (pivot * cols ))) (PreH24 : ((pivot * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH26 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur n cols M )) (PreH30 : (rank_inv_mod zp n k M0 M )) (PreH31 : (found = 1)) (PreH32 : (k <= pivot)) (PreH33 : (pivot < n)) (PreH34 : (k <= col)) (PreH35 : (col < n)) (PreH36 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_11 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (col >= n)) (PreH23 : (INT_MIN <= (pivot * cols ))) (PreH24 : ((pivot * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH26 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur n cols M )) (PreH30 : (rank_inv_mod zp n k M0 M )) (PreH31 : (found = 0)) (PreH32 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_12 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (0 <= ((pivot * cols ) + col ))) (PreH23 : (((pivot * cols ) + col ) < (n * cols ))) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 1)) (PreH33 : (k <= pivot)) (PreH34 : (pivot < n)) (PreH35 : (k <= col)) (PreH36 : (col < n)) (PreH37 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_13 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (0 <= ((pivot * cols ) + col ))) (PreH23 : (((pivot * cols ) + col ) < (n * cols ))) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 0)) (PreH33 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_14 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (col >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 0)) (PreH33 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_15 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (0 <= ((pivot * cols ) + col ))) (PreH24 : (((pivot * cols ) + col ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 1)) (PreH34 : (k <= pivot)) (PreH35 : (pivot < n)) (PreH36 : (k <= col)) (PreH37 : (col < n)) (PreH38 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_16 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (0 <= ((pivot * cols ) + col ))) (PreH24 : (((pivot * cols ) + col ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 0)) (PreH34 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_17 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col <> n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (col >= n)) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 0)) (PreH34 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_18 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col = n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 0)) (PreH35 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition rank_mod_gmp_safety_wit_19 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col = n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 0)) (PreH35 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_safety_wit_20 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col = n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (col >= n)) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 0)) (PreH34 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition rank_mod_gmp_safety_wit_21 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col = n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (col >= n)) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 0)) (PreH34 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_safety_wit_22 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col <> n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 0)) (PreH35 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "sign" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (((pivot * cols ) + col ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((pivot * cols ) + col )) ”
.

Definition rank_mod_gmp_safety_wit_23 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col <> n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 0)) (PreH35 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "sign" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot * cols )) ”
.

Definition rank_mod_gmp_safety_wit_24 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) < 0)) (PreH2 : (retval = (-1))) (PreH3 : (col <> n)) (PreH4 : (found = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (p <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= pivot)) (PreH21 : (pivot <= n)) (PreH22 : (0 <= col)) (PreH23 : (col <= n)) (PreH24 : (0 <= found)) (PreH25 : (found <= 1)) (PreH26 : (0 <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH31 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH32 : (rep_matrix l n cols M0 )) (PreH33 : (mat_mod zp n cols M0 )) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (rank_inv_mod zp n k M0 M )) (PreH36 : (found = 0)) (PreH37 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_25 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) = 0)) (PreH2 : (retval = 0)) (PreH3 : (col <> n)) (PreH4 : (found = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (p <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= pivot)) (PreH21 : (pivot <= n)) (PreH22 : (0 <= col)) (PreH23 : (col <= n)) (PreH24 : (0 <= found)) (PreH25 : (found <= 1)) (PreH26 : (0 <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH31 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH32 : (rep_matrix l n cols M0 )) (PreH33 : (mat_mod zp n cols M0 )) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (rank_inv_mod zp n k M0 M )) (PreH36 : (found = 0)) (PreH37 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_26 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) > 0)) (PreH2 : (retval = 1)) (PreH3 : (col <> n)) (PreH4 : (found = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (p <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= pivot)) (PreH21 : (pivot <= n)) (PreH22 : (0 <= col)) (PreH23 : (col <= n)) (PreH24 : (0 <= found)) (PreH25 : (found <= 1)) (PreH26 : (0 <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH31 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH32 : (rep_matrix l n cols M0 )) (PreH33 : (mat_mod zp n cols M0 )) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (rank_inv_mod zp n k M0 M )) (PreH36 : (found = 0)) (PreH37 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_27 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_28 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_29 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_30 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ ((col + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (col + 1 )) ”
.

Definition rank_mod_gmp_safety_wit_31 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_safety_wit_32 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_safety_wit_33 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "sign" ) )) # Int  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_safety_wit_34 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (pivot >= n)) (PreH23 : (INT_MIN <= (pivot * cols ))) (PreH24 : ((pivot * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH26 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur n cols M )) (PreH30 : (rank_inv_mod zp n k M0 M )) (PreH31 : (found = 0)) (PreH32 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_35 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (col >= n)) (PreH23 : (INT_MIN <= (pivot * cols ))) (PreH24 : ((pivot * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH26 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur n cols M )) (PreH30 : (rank_inv_mod zp n k M0 M )) (PreH31 : (found = 0)) (PreH32 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_36 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= pivot)) (PreH17 : (pivot <= n)) (PreH18 : (0 <= col)) (PreH19 : (col <= n)) (PreH20 : (0 <= found)) (PreH21 : (found <= 1)) (PreH22 : (0 <= ((pivot * cols ) + col ))) (PreH23 : (((pivot * cols ) + col ) < (n * cols ))) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 0)) (PreH33 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_37 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (0 <= ((pivot * cols ) + col ))) (PreH24 : (((pivot * cols ) + col ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 1)) (PreH34 : (k <= pivot)) (PreH35 : (pivot < n)) (PreH36 : (k <= col)) (PreH37 : (col < n)) (PreH38 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_38 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (pivot >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 0)) (PreH33 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_39 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (col >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 0)) (PreH33 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_40 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (0 <= ((pivot * cols ) + col ))) (PreH24 : (((pivot * cols ) + col ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 0)) (PreH34 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_41 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (found <> 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 1)) (PreH35 : (k <= pivot)) (PreH36 : (pivot < n)) (PreH37 : (k <= col)) (PreH38 : (col < n)) (PreH39 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_42 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= ((k * cols ) + k ))) (PreH17 : (((k * cols ) + k ) < (n * cols ))) (PreH18 : (INT_MIN <= (k * cols ))) (PreH19 : ((k * cols ) <= INT_MAX)) (PreH20 : (INT_MIN <= ((k * cols ) + k ))) (PreH21 : (((k * cols ) + k ) <= INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (rep_matrix l n cols M0 )) (PreH25 : (mat_mod zp n cols M0 )) (PreH26 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH27 : (mat_mod zp n cols M1 )) (PreH28 : (rank_inv_mod zp n k M0 M1 )) (PreH29 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((( &( "factor" ) )) # Ptr  |-> retval_3)
  **  ((( &( "inv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "pv" ) )) # Ptr  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
|--
  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k * cols ) + k )) ”
.

Definition rank_mod_gmp_safety_wit_43 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= ((k * cols ) + k ))) (PreH17 : (((k * cols ) + k ) < (n * cols ))) (PreH18 : (INT_MIN <= (k * cols ))) (PreH19 : ((k * cols ) <= INT_MAX)) (PreH20 : (INT_MIN <= ((k * cols ) + k ))) (PreH21 : (((k * cols ) + k ) <= INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (rep_matrix l n cols M0 )) (PreH25 : (mat_mod zp n cols M0 )) (PreH26 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH27 : (mat_mod zp n cols M1 )) (PreH28 : (rank_inv_mod zp n k M0 M1 )) (PreH29 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((( &( "factor" ) )) # Ptr  |-> retval_3)
  **  ((( &( "inv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "pv" ) )) # Ptr  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
|--
  “ ((k * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k * cols )) ”
.

Definition rank_mod_gmp_safety_wit_44 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (l2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= zinv)) (PreH19 : (zinv < zp)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (rep_matrix l2 n cols M2 )) (PreH23 : (mat_mod zp n cols M2 )) (PreH24 : (rank_inv_mod zp n k M0 M2 )) (PreH25 : (pivot_column_prefix_ready zp n k 0 M2 )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor 0 )
  **  (mpz_array aug (n * cols ) l2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_45 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (pv <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (factor <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (0 <= k)) (PreH18 : (k < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (i >= n)) (PreH22 : (INT_MIN <= (i * cols ))) (PreH23 : ((i * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + k ))) (PreH25 : (((i * cols ) + k ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M0 )) (PreH27 : (mat_mod zp n cols M0 )) (PreH28 : (rep_matrix lcur2 n cols Mcur )) (PreH29 : (mat_mod zp n cols Mcur )) (PreH30 : (rank_inv_mod zp n k M0 Mcur )) (PreH31 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_46 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "fs" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
|--
  “ (((i * cols ) + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * cols ) + k )) ”
.

Definition rank_mod_gmp_safety_wit_47 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "fs" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
|--
  “ ((i * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * cols )) ”
.

Definition rank_mod_gmp_safety_wit_48 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) < 0)) (PreH2 : (retval = (-1))) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (i <> k)) (PreH23 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH24 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH25 : (rep_matrix l n cols M0 )) (PreH26 : (mat_mod zp n cols M0 )) (PreH27 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH28 : (mat_mod zp n (n + 1 ) Mcur )) (PreH29 : (rank_inv_mod zp n k M0 Mcur )) (PreH30 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  ((( &( "fs" ) )) # Int  |->_)
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_49 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH2 : (retval = 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (i <> k)) (PreH23 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH24 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH25 : (rep_matrix l n cols M0 )) (PreH26 : (mat_mod zp n cols M0 )) (PreH27 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH28 : (mat_mod zp n (n + 1 ) Mcur )) (PreH29 : (rank_inv_mod zp n k M0 Mcur )) (PreH30 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  ((( &( "fs" ) )) # Int  |-> retval)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_50 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH2 : (retval = 1)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (i <> k)) (PreH23 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH24 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH25 : (rep_matrix l n cols M0 )) (PreH26 : (mat_mod zp n cols M0 )) (PreH27 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH28 : (mat_mod zp n (n + 1 ) Mcur )) (PreH29 : (rank_inv_mod zp n k M0 Mcur )) (PreH30 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  ((( &( "fs" ) )) # Int  |-> retval)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rank_mod_gmp_safety_wit_51 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (i <> k)) (PreH24 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH25 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH26 : (rep_matrix l n cols M0 )) (PreH27 : (mat_mod zp n cols M0 )) (PreH28 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH29 : (mat_mod zp n (n + 1 ) Mcur )) (PreH30 : (rank_inv_mod zp n k M0 Mcur )) (PreH31 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  ((( &( "fs" ) )) # Int  |-> retval)
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_52 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (i <> k)) (PreH24 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH25 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH26 : (rep_matrix l n cols M0 )) (PreH27 : (mat_mod zp n cols M0 )) (PreH28 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH29 : (mat_mod zp n (n + 1 ) Mcur )) (PreH30 : (rank_inv_mod zp n k M0 Mcur )) (PreH31 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  ((( &( "fs" ) )) # Int  |-> retval)
|--
  “ False ”
.

Definition rank_mod_gmp_safety_wit_53 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)))) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)))) )) (PreH3 : (retval <> 0)) (PreH4 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH5 : (retval = 1)) (PreH6 : (aug <> 0)) (PreH7 : (p <> 0)) (PreH8 : (pv <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (factor <> 0)) (PreH11 : (cols = (n + 1 ))) (PreH12 : (cols = (n + 1 ))) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * cols ))) (PreH18 : ((n * cols ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (i <> k)) (PreH26 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH27 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH31 : (mat_mod zp n (n + 1 ) Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition rank_mod_gmp_safety_wit_54 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)))) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)))) )) (PreH3 : (retval <> 0)) (PreH4 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH5 : (retval = 1)) (PreH6 : (aug <> 0)) (PreH7 : (p <> 0)) (PreH8 : (pv <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (factor <> 0)) (PreH11 : (cols = (n + 1 ))) (PreH12 : (cols = (n + 1 ))) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * cols ))) (PreH18 : ((n * cols ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (i <> k)) (PreH26 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH27 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH31 : (mat_mod zp n (n + 1 ) Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_safety_wit_55 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (i <> k)) (PreH24 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH25 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH26 : (rep_matrix l n cols M0 )) (PreH27 : (mat_mod zp n cols M0 )) (PreH28 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH29 : (mat_mod zp n (n + 1 ) Mcur )) (PreH30 : (rank_inv_mod zp n k M0 Mcur )) (PreH31 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition rank_mod_gmp_safety_wit_56 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (i <> k)) (PreH24 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH25 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH26 : (rep_matrix l n cols M0 )) (PreH27 : (mat_mod zp n cols M0 )) (PreH28 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH29 : (mat_mod zp n (n + 1 ) Mcur )) (PreH30 : (rank_inv_mod zp n k M0 Mcur )) (PreH31 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_safety_wit_57 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i = k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition rank_mod_gmp_safety_wit_58 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i = k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_safety_wit_59 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (Mdone: matrix) (ldone: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (cols = (n + 1 ))) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (rep_matrix l n cols M0 )) (PreH16 : (mat_mod zp n cols M0 )) (PreH17 : (rep_matrix ldone n cols Mdone )) (PreH18 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition rank_mod_gmp_safety_wit_60 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (Mdone: matrix) (ldone: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (cols = (n + 1 ))) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (rep_matrix l n cols M0 )) (PreH16 : (mat_mod zp n cols M0 )) (PreH17 : (rep_matrix ldone n cols Mdone )) (PreH18 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rank_mod_gmp_entail_wit_1 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (2 <= zp)) (PreH6 : (prime zp )) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (rep_matrix l n (n + 1 ) M0 )) (PreH10 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  EX (M: matrix)  (lcur: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_matrix lcur n (n + 1 ) M ) ”
  &&  “ (rank_inv_mod zp n 0 M0 M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (2 <= zp)) (PreH6 : (prime zp )) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (rep_matrix l n (n + 1 ) M0 )) (PreH10 : (mat_mod zp n (n + 1 ) M0 )),
  TT && emp 
|--
  EX (M: matrix) ,
  “ (0 <= 0) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (rank_inv_mod zp n 0 M0 M ) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_2 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lcur n cols M )) (PreH19 : (rank_inv_mod zp n k M0 M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (0 = 0) ”
  &&  “ (search_submatrix_zero_prefix_mod n k k k M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lcur n cols M )) (PreH19 : (rank_inv_mod zp n k M0 M )),
  TT && emp 
|--
  “ (search_submatrix_zero_prefix_mod n k k k M ) ”
  &&  “ (((k * (n + 1 ) ) + k ) < (n * (n + 1 ) )) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_2_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lcur n cols M )) (PreH19 : (rank_inv_mod zp n k M0 M )),
  (search_submatrix_zero_prefix_mod n k k k M )
.

Definition rank_mod_gmp_entail_wit_2_split_goal_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lcur n cols M )) (PreH19 : (rank_inv_mod zp n k M0 M )),
  (((k * (n + 1 ) ) + k ) < (n * (n + 1 ) ))
.

Definition rank_mod_gmp_entail_wit_3_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col = n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 0)) (PreH35 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ (0 <= (((pivot + 1 ) * cols ) + k )) ”
  &&  “ ((((pivot + 1 ) * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((pivot + 1 ) * cols )) ”
  &&  “ (((pivot + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((pivot + 1 ) * cols ) + k )) ”
  &&  “ ((((pivot + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (found = 0) ”
  &&  “ (search_submatrix_zero_prefix_mod n k (pivot + 1 ) k M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur ))
  ||
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ ((pivot + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((pivot + 1 ) * cols )) ”
  &&  “ (((pivot + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((pivot + 1 ) * cols ) + k )) ”
  &&  “ ((((pivot + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (found = 0) ”
  &&  “ (search_submatrix_zero_prefix_mod n k (pivot + 1 ) k M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur ))
.

Definition rank_mod_gmp_entail_wit_3_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col = n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (col >= n)) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 0)) (PreH34 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ (0 <= (((pivot + 1 ) * cols ) + k )) ”
  &&  “ ((((pivot + 1 ) * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((pivot + 1 ) * cols )) ”
  &&  “ (((pivot + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((pivot + 1 ) * cols ) + k )) ”
  &&  “ ((((pivot + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (found = 0) ”
  &&  “ (search_submatrix_zero_prefix_mod n k (pivot + 1 ) k M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur ))
  ||
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ ((pivot + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((pivot + 1 ) * cols )) ”
  &&  “ (((pivot + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((pivot + 1 ) * cols ) + k )) ”
  &&  “ ((((pivot + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (found = 0) ”
  &&  “ (search_submatrix_zero_prefix_mod n k (pivot + 1 ) k M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur ))
.

Definition rank_mod_gmp_entail_wit_3_3 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z p zp )
|--
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= n) ”
  &&  “ (0 <= (col + 1 )) ”
  &&  “ ((col + 1 ) <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ (0 <= ((pivot * cols ) + (col + 1 ) )) ”
  &&  “ (((pivot * cols ) + (col + 1 ) ) < (n * cols )) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + (col + 1 ) )) ”
  &&  “ (((pivot * cols ) + (col + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (found = 0) ”
  &&  “ (search_submatrix_zero_prefix_mod n k pivot (col + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur ))
  ||
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= n) ”
  &&  “ (0 <= (col + 1 )) ”
  &&  “ ((col + 1 ) <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ ((col + 1 ) >= n) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + (col + 1 ) )) ”
  &&  “ (((pivot * cols ) + (col + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (found = 0) ”
  &&  “ (search_submatrix_zero_prefix_mod n k pivot (col + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur ))
.

Definition rank_mod_gmp_entail_wit_3_4 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z p zp )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= n) ”
  &&  “ (0 <= col) ”
  &&  “ (col <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= ((pivot * cols ) + col )) ”
  &&  “ (((pivot * cols ) + col ) < (n * cols )) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + col )) ”
  &&  “ (((pivot * cols ) + col ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (1 = 1) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (k <= col) ”
  &&  “ (col < n) ”
  &&  “ (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  TT && emp 
|--
  “ (k <= col) ”
  &&  “ (k <= pivot) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_3_4_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (k <= col)
.

Definition rank_mod_gmp_entail_wit_3_4_split_goal_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (k <= pivot)
.

Definition rank_mod_gmp_entail_wit_3_5 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z p zp )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= n) ”
  &&  “ (0 <= col) ”
  &&  “ (col <= n) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= ((pivot * cols ) + col )) ”
  &&  “ (((pivot * cols ) + col ) < (n * cols )) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + col )) ”
  &&  “ (((pivot * cols ) + col ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (1 = 1) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (k <= col) ”
  &&  “ (col < n) ”
  &&  “ (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  TT && emp 
|--
  “ (k <= col) ”
  &&  “ (k <= pivot) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_3_5_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (k <= col)
.

Definition rank_mod_gmp_entail_wit_3_5_split_goal_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (col <> n)) (PreH5 : (found = 0)) (PreH6 : (pivot < n)) (PreH7 : (aug <> 0)) (PreH8 : (p <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (0 <= found)) (PreH26 : (found <= 1)) (PreH27 : (0 <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH32 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH33 : (rep_matrix l n cols M0 )) (PreH34 : (mat_mod zp n cols M0 )) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (rank_inv_mod zp n k M0 M )) (PreH37 : (found = 0)) (PreH38 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (k <= pivot)
.

Definition rank_mod_gmp_entail_wit_4 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (found <> 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 1)) (PreH35 : (k <= pivot)) (PreH36 : (pivot < n)) (PreH37 : (k <= col)) (PreH38 : (col < n)) (PreH39 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (k <= col) ”
  &&  “ (col < n) ”
  &&  “ (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n (n + 1 ) M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (found <> 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 1)) (PreH35 : (k <= pivot)) (PreH36 : (pivot < n)) (PreH37 : (k <= col)) (PreH38 : (col < n)) (PreH39 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
).

Definition rank_mod_gmp_entail_wit_4_split_goal_spatial :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found <> 0)) (PreH2 : (found <> 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 1)) (PreH35 : (k <= pivot)) (PreH36 : (pivot < n)) (PreH37 : (k <= col)) (PreH38 : (col < n)) (PreH39 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
.

Definition rank_mod_gmp_entail_wit_5 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (cols = (n + 1 ))) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (k <= pivot)) (PreH16 : (pivot < n)) (PreH17 : (k <= col)) (PreH18 : (col < n)) (PreH19 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (rep_matrix lcur n (n + 1 ) M )) (PreH23 : (rank_inv_mod zp n k M0 M )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (k <= col) ”
  &&  “ (col < n) ”
  &&  “ (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n (n + 1 ) M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
.

Definition rank_mod_gmp_entail_wit_6_1 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_swap (M) (k) (pivot)) )) (PreH2 : (pivot <> k)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (k <= pivot)) (PreH18 : (pivot < n)) (PreH19 : (k <= col)) (PreH20 : (col < n)) (PreH21 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)) (PreH22 : (rep_matrix l n cols M0 )) (PreH23 : (mat_mod zp n cols M0 )) (PreH24 : (rep_matrix lcur n (n + 1 ) M )) (PreH25 : (rank_inv_mod zp n k M0 M )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
|--
  EX (Mswap: matrix)  (lswap: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lswap n (n + 1 ) Mswap ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mswap ) ”
  &&  “ (rank_inv_mod zp n k M0 Mswap ) ”
  &&  “ (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lswap )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_swap (M) (k) (pivot)) )) (PreH2 : (pivot <> k)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (k <= pivot)) (PreH18 : (pivot < n)) (PreH19 : (k <= col)) (PreH20 : (col < n)) (PreH21 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)) (PreH22 : (rep_matrix l n cols M0 )) (PreH23 : (mat_mod zp n cols M0 )) (PreH24 : (rep_matrix lcur n (n + 1 ) M )) (PreH25 : (rank_inv_mod zp n k M0 M )),
  TT && emp 
|--
  EX (Mswap: matrix) ,
  “ (0 <= col) ”
  &&  “ (rep_matrix l2 n (n + 1 ) Mswap ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mswap ) ”
  &&  “ (rank_inv_mod zp n k M0 Mswap ) ”
  &&  “ (((@Znth Z) (((k * (n + 1 ) ) + col )) (l2) (0)) <> 0) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_6_2 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z)  (PreH1 : (pivot = k)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (k <= pivot)) (PreH17 : (pivot < n)) (PreH18 : (k <= col)) (PreH19 : (col < n)) (PreH20 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (rep_matrix lcur n (n + 1 ) M )) (PreH24 : (rank_inv_mod zp n k M0 M )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
|--
  EX (Mswap: matrix)  (lswap: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lswap n (n + 1 ) Mswap ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mswap ) ”
  &&  “ (rank_inv_mod zp n k M0 Mswap ) ”
  &&  “ (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lswap )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z)  (PreH1 : (pivot = k)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (k <= pivot)) (PreH17 : (pivot < n)) (PreH18 : (k <= col)) (PreH19 : (col < n)) (PreH20 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (rep_matrix lcur n (n + 1 ) M )) (PreH24 : (rank_inv_mod zp n k M0 M )),
  TT && emp 
|--
  EX (Mswap: matrix) ,
  “ (0 <= col) ”
  &&  “ (rep_matrix lcur n (n + 1 ) Mswap ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mswap ) ”
  &&  “ (rank_inv_mod zp n k M0 Mswap ) ”
  &&  “ (((@Znth Z) (((k * (n + 1 ) ) + col )) (lcur) (0)) <> 0) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_7 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (cols: Z) (k: Z) (col: Z) (Mswap: matrix) (lswap: (@list Z))  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (cols = (n + 1 ))) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (rep_matrix lswap n (n + 1 ) Mswap )) (PreH20 : (mat_mod zp n (n + 1 ) Mswap )) (PreH21 : (rank_inv_mod zp n k M0 Mswap )) (PreH22 : (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0)),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lswap )
|--
  EX (Mswap_2: matrix)  (lswap_2: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lswap_2 n (n + 1 ) Mswap_2 ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mswap_2 ) ”
  &&  “ (rank_inv_mod zp n k M0 Mswap_2 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + col )) (lswap_2) (0)) <> 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lswap_2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (cols: Z) (k: Z) (col: Z) (Mswap: matrix) (lswap: (@list Z))  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (cols = (n + 1 ))) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (rep_matrix lswap n (n + 1 ) Mswap )) (PreH20 : (mat_mod zp n (n + 1 ) Mswap )) (PreH21 : (rank_inv_mod zp n k M0 Mswap )) (PreH22 : (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0)),
  TT && emp 
|--
  EX (Mswap_2: matrix) ,
  “ (rep_matrix lswap n (n + 1 ) Mswap_2 ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mswap_2 ) ”
  &&  “ (rank_inv_mod zp n k M0 Mswap_2 ) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_8_1 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (Mswap: matrix) (lswap: (@list Z)) (cols: Z) (k: Z) (col: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_col_swap (Mswap) (k) (col)) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_col_swap (Mswap) (k) (col)) )) (PreH3 : (col <> k)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= col)) (PreH19 : (col < n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (rep_matrix lswap n (n + 1 ) Mswap )) (PreH23 : (mat_mod zp n (n + 1 ) Mswap )) (PreH24 : (rank_inv_mod zp n k M0 Mswap )) (PreH25 : (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0)),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
|--
  EX (M1: matrix)  (l1: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (Mswap: matrix) (lswap: (@list Z)) (cols: Z) (k: Z) (col: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_col_swap (Mswap) (k) (col)) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_col_swap (Mswap) (k) (col)) )) (PreH3 : (col <> k)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= col)) (PreH19 : (col < n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (rep_matrix lswap n (n + 1 ) Mswap )) (PreH23 : (mat_mod zp n (n + 1 ) Mswap )) (PreH24 : (rank_inv_mod zp n k M0 Mswap )) (PreH25 : (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0)),
  TT && emp 
|--
  EX (M1: matrix) ,
  “ (0 <= ((k * (n + 1 ) ) + k )) ”
  &&  “ (((k * (n + 1 ) ) + k ) < (n * (n + 1 ) )) ”
  &&  “ (INT_MIN <= (k * (n + 1 ) )) ”
  &&  “ ((k * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * (n + 1 ) ) + k )) ”
  &&  “ (((k * (n + 1 ) ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * (n + 1 ) ) + k )) (l2) (0)) <> 0) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_8_2 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (Mswap: matrix) (lswap: (@list Z)) (cols: Z) (k: Z) (col: Z)  (PreH1 : (col = k)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix lswap n (n + 1 ) Mswap )) (PreH21 : (mat_mod zp n (n + 1 ) Mswap )) (PreH22 : (rank_inv_mod zp n k M0 Mswap )) (PreH23 : (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0)),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lswap )
|--
  EX (M1: matrix)  (l1: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (Mswap: matrix) (lswap: (@list Z)) (cols: Z) (k: Z) (col: Z)  (PreH1 : (col = k)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix lswap n (n + 1 ) Mswap )) (PreH21 : (mat_mod zp n (n + 1 ) Mswap )) (PreH22 : (rank_inv_mod zp n k M0 Mswap )) (PreH23 : (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0)),
  TT && emp 
|--
  EX (M1: matrix) ,
  “ (0 <= ((k * (n + 1 ) ) + k )) ”
  &&  “ (((k * (n + 1 ) ) + k ) < (n * (n + 1 ) )) ”
  &&  “ (INT_MIN <= (k * (n + 1 ) )) ”
  &&  “ ((k * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * (n + 1 ) ) + k )) ”
  &&  “ (((k * (n + 1 ) ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lswap n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * (n + 1 ) ) + k )) (lswap) (0)) <> 0) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_9 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (inv: Z)  (PreH1 : (mod_inverse_spec zp ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) inv )) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (0 <= ((k * cols ) + k ))) (PreH18 : (((k * cols ) + k ) < (n * cols ))) (PreH19 : (INT_MIN <= (k * cols ))) (PreH20 : ((k * cols ) <= INT_MAX)) (PreH21 : (INT_MIN <= ((k * cols ) + k ))) (PreH22 : (((k * cols ) + k ) <= INT_MAX)) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (rep_matrix l n cols M0 )) (PreH26 : (mat_mod zp n cols M0 )) (PreH27 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH28 : (mat_mod zp n cols M1 )) (PreH29 : (rank_inv_mod zp n k M0 M1 )) (PreH30 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (store_Z retval_2 inv )
  **  (store_Z retval ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval_3 0 )
|--
  EX (zinv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv ) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  (store_Z p zp )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_2 zinv )
  **  (store_Z retval_3 0 )
  **  (mpz_array aug (n * (n + 1 ) ) l1 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (inv: Z)  (PreH1 : (mod_inverse_spec zp ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) inv )) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (0 <= ((k * cols ) + k ))) (PreH18 : (((k * cols ) + k ) < (n * cols ))) (PreH19 : (INT_MIN <= (k * cols ))) (PreH20 : ((k * cols ) <= INT_MAX)) (PreH21 : (INT_MIN <= ((k * cols ) + k ))) (PreH22 : (((k * cols ) + k ) <= INT_MAX)) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (rep_matrix l n cols M0 )) (PreH26 : (mat_mod zp n cols M0 )) (PreH27 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH28 : (mat_mod zp n cols M1 )) (PreH29 : (rank_inv_mod zp n k M0 M1 )) (PreH30 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (store_Z retval_2 inv )
  **  (store_Z retval ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval_3 0 )
|--
  EX (zinv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv ) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  (store_Z p zp )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_2 zinv )
  **  (store_Z retval_3 0 )
  **  (mpz_array aug (n * (n + 1 ) ) l1 )
).

Definition rank_mod_gmp_entail_wit_10 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M1) (k) (zinv)) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M1) (k) (zinv)) )) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= zinv)) (PreH21 : (zinv < zp)) (PreH22 : (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv )) (PreH23 : (rep_matrix l n cols M0 )) (PreH24 : (mat_mod zp n cols M0 )) (PreH25 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH26 : (mat_mod zp n (n + 1 ) M1 )) (PreH27 : (rank_inv_mod zp n k M0 M1 )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z factor 0 )
|--
  EX (zinv_2: Z)  (M2: matrix)  (l2_2: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= zinv_2) ”
  &&  “ (zinv_2 < zp) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l2_2 n cols M2 ) ”
  &&  “ (mat_mod zp n cols M2 ) ”
  &&  “ (rank_inv_mod zp n k M0 M2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k 0 M2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv_2 )
  **  (store_Z factor 0 )
  **  (mpz_array aug (n * cols ) l2_2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M1) (k) (zinv)) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M1) (k) (zinv)) )) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= zinv)) (PreH21 : (zinv < zp)) (PreH22 : (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv )) (PreH23 : (rep_matrix l n cols M0 )) (PreH24 : (mat_mod zp n cols M0 )) (PreH25 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH26 : (mat_mod zp n (n + 1 ) M1 )) (PreH27 : (rank_inv_mod zp n k M0 M1 )),
  TT && emp 
|--
  EX (M2: matrix) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M2 ) ”
  &&  “ (rank_inv_mod zp n k M0 M2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k 0 M2 ) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_11 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (l2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= zinv)) (PreH19 : (zinv < zp)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (rep_matrix l2 n cols M2 )) (PreH23 : (mat_mod zp n cols M2 )) (PreH24 : (rank_inv_mod zp n k M0 M2 )) (PreH25 : (pivot_column_prefix_ready zp n k 0 M2 )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor 0 )
  **  (mpz_array aug (n * cols ) l2 )
|--
  EX (Mcur: matrix)  (lcur2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= ((0 * cols ) + k )) ”
  &&  “ (((0 * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (0 * cols )) ”
  &&  “ ((0 * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((0 * cols ) + k )) ”
  &&  “ (((0 * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2 n cols Mcur ) ”
  &&  “ (mat_mod zp n cols Mcur ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k 0 Mcur ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (zinv: Z) (M2: matrix) (l2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= zinv)) (PreH19 : (zinv < zp)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (rep_matrix l2 n cols M2 )) (PreH23 : (mat_mod zp n cols M2 )) (PreH24 : (rank_inv_mod zp n k M0 M2 )) (PreH25 : (pivot_column_prefix_ready zp n k 0 M2 )),
  TT && emp 
|--
  EX (Mcur: matrix) ,
  “ (0 <= 0) ”
  &&  “ (0 <= ((0 * (n + 1 ) ) + k )) ”
  &&  “ (((0 * (n + 1 ) ) + k ) < (n * (n + 1 ) )) ”
  &&  “ (INT_MIN <= (0 * (n + 1 ) )) ”
  &&  “ ((0 * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((0 * (n + 1 ) ) + k )) ”
  &&  “ (((0 * (n + 1 ) ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l2 n (n + 1 ) Mcur ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mcur ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k 0 Mcur ) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_12 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (mpz_array aug (n * cols ) lcur2 )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <> k) ”
  &&  “ (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0))) ”
  &&  “ (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2 n (n + 1 ) Mcur ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mcur ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (mpz_array aug (n * cols ) lcur2 )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  “ (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) < zp) ”
  &&  “ (0 <= ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0))) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
).

Definition rank_mod_gmp_entail_wit_12_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (mpz_array aug (n * cols ) lcur2 )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  “ (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) < zp) ”
.

Definition rank_mod_gmp_entail_wit_12_split_goal_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (mpz_array aug (n * cols ) lcur2 )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  “ (0 <= ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0))) ”
.

Definition rank_mod_gmp_entail_wit_12_split_goal_spatial :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (mpz_array aug (n * cols ) lcur2 )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
.

Definition rank_mod_gmp_entail_wit_13_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)))) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)))) )) (PreH3 : (retval <> 0)) (PreH4 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH5 : (retval = 1)) (PreH6 : (aug <> 0)) (PreH7 : (p <> 0)) (PreH8 : (pv <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (factor <> 0)) (PreH11 : (cols = (n + 1 ))) (PreH12 : (cols = (n + 1 ))) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * cols ))) (PreH18 : ((n * cols ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (i <> k)) (PreH26 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH27 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH31 : (mat_mod zp n (n + 1 ) Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  (EX (Mcur_2: matrix)  (lcur2_2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2_2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2_2 ))
  ||
  (EX (Mcur_2: matrix)  (lcur2_2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2_2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2_2 ))
.

Definition rank_mod_gmp_entail_wit_13_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (i <> k)) (PreH24 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH25 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH26 : (rep_matrix l n cols M0 )) (PreH27 : (mat_mod zp n cols M0 )) (PreH28 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH29 : (mat_mod zp n (n + 1 ) Mcur )) (PreH30 : (rank_inv_mod zp n k M0 Mcur )) (PreH31 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
|--
  (EX (Mcur_2: matrix)  (lcur2_2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2_2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2_2 ))
  ||
  (EX (Mcur_2: matrix)  (lcur2_2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2_2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2_2 ))
.

Definition rank_mod_gmp_entail_wit_13_3 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i = k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
|--
  (EX (Mcur_2: matrix)  (lcur2_2: (@list Z))  (zfactor_2: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2_2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor_2 )
  **  (mpz_array aug (n * cols ) lcur2_2 ))
  ||
  (EX (Mcur_2: matrix)  (lcur2_2: (@list Z))  (zfactor_2: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2_2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor_2 )
  **  (mpz_array aug (n * cols ) lcur2_2 ))
.

Definition rank_mod_gmp_entail_wit_14_1 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (pv <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (factor <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (0 <= k)) (PreH18 : (k < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (i >= n)) (PreH22 : (INT_MIN <= (i * cols ))) (PreH23 : ((i * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + k ))) (PreH25 : (((i * cols ) + k ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M0 )) (PreH27 : (mat_mod zp n cols M0 )) (PreH28 : (rep_matrix lcur2 n cols Mcur )) (PreH29 : (mat_mod zp n cols Mcur )) (PreH30 : (rank_inv_mod zp n k M0 Mcur )) (PreH31 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
|--
  EX (Mdone: matrix)  (ldone: (@list Z))  (zfactor3: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor3 )
  **  (mpz_array aug (n * cols ) ldone )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (pv <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (factor <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (0 <= k)) (PreH18 : (k < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (i >= n)) (PreH22 : (INT_MIN <= (i * cols ))) (PreH23 : ((i * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((i * cols ) + k ))) (PreH25 : (((i * cols ) + k ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M0 )) (PreH27 : (mat_mod zp n cols M0 )) (PreH28 : (rep_matrix lcur2 n cols Mcur )) (PreH29 : (mat_mod zp n cols Mcur )) (PreH30 : (rank_inv_mod zp n k M0 Mcur )) (PreH31 : (pivot_column_prefix_ready zp n k i Mcur )),
  TT && emp 
|--
  EX (Mdone: matrix) ,
  “ (rep_matrix lcur2 n (n + 1 ) Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_14_2 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (pv <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (factor <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (0 <= k)) (PreH18 : (k < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= ((i * cols ) + k ))) (PreH22 : (((i * cols ) + k ) < (n * cols ))) (PreH23 : (INT_MIN <= (i * cols ))) (PreH24 : ((i * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + k ))) (PreH26 : (((i * cols ) + k ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur2 n cols Mcur )) (PreH30 : (mat_mod zp n cols Mcur )) (PreH31 : (rank_inv_mod zp n k M0 Mcur )) (PreH32 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
|--
  EX (Mdone: matrix)  (ldone: (@list Z))  (zfactor3: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor3 )
  **  (mpz_array aug (n * cols ) ldone )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (pv <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (factor <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (0 <= k)) (PreH18 : (k < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= ((i * cols ) + k ))) (PreH22 : (((i * cols ) + k ) < (n * cols ))) (PreH23 : (INT_MIN <= (i * cols ))) (PreH24 : ((i * cols ) <= INT_MAX)) (PreH25 : (INT_MIN <= ((i * cols ) + k ))) (PreH26 : (((i * cols ) + k ) <= INT_MAX)) (PreH27 : (rep_matrix l n cols M0 )) (PreH28 : (mat_mod zp n cols M0 )) (PreH29 : (rep_matrix lcur2 n cols Mcur )) (PreH30 : (mat_mod zp n cols Mcur )) (PreH31 : (rank_inv_mod zp n k M0 Mcur )) (PreH32 : (pivot_column_prefix_ready zp n k i Mcur )),
  TT && emp 
|--
  EX (Mdone: matrix) ,
  “ (rep_matrix lcur2 n (n + 1 ) Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_15 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix ldone n cols Mdone )) (PreH21 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
|--
  EX (Mdone_2: matrix)  (ldone_2: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone_2 n cols Mdone_2 ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone_2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone_2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix ldone n cols Mdone )) (PreH21 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  TT && emp 
|--
  EX (Mdone_2: matrix) ,
  “ (rep_matrix ldone n (n + 1 ) Mdone_2 ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone_2 ) ”
  &&  emp
).

Definition rank_mod_gmp_entail_wit_16 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (Mdone: matrix) (ldone: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (cols = (n + 1 ))) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (rep_matrix l n cols M0 )) (PreH16 : (mat_mod zp n cols M0 )) (PreH17 : (rep_matrix ldone n cols Mdone )) (PreH18 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
.

Definition rank_mod_gmp_entail_wit_17 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (Mdone: matrix) (ldone: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (cols = (n + 1 ))) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : (rep_matrix l n cols M0 )) (PreH16 : (mat_mod zp n cols M0 )) (PreH17 : (rep_matrix ldone n cols Mdone )) (PreH18 : (rank_inv_mod zp n k M0 Mdone )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
|--
  EX (M: matrix)  (lcur: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (Mdone: matrix) (ldone: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (cols = (n + 1 ))) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (0 <= k)) (PreH14 : (k <= n)) (PreH15 : (rep_matrix l n cols M0 )) (PreH16 : (mat_mod zp n cols M0 )) (PreH17 : (rep_matrix ldone n cols Mdone )) (PreH18 : (rank_inv_mod zp n k M0 Mdone )),
  TT && emp 
|--
  EX (M: matrix) ,
  “ (rep_matrix ldone n (n + 1 ) M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  emp
).

Definition rank_mod_gmp_return_wit_1 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (cols: Z) (k: Z) (M: matrix) (lcur: (@list Z))  (PreH1 : (k >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lcur n cols M )) (PreH19 : (rank_inv_mod zp n k M0 M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 k M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (cols: Z) (k: Z) (M: matrix) (lcur: (@list Z))  (PreH1 : (k >= n)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k <= n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lcur n cols M )) (PreH19 : (rank_inv_mod zp n k M0 M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 k M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition rank_mod_gmp_return_wit_2 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (pivot >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 0)) (PreH33 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 k M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (pivot >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 0)) (PreH33 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 k M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition rank_mod_gmp_return_wit_3 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (col >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 0)) (PreH33 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 k M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (col >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH27 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (rank_inv_mod zp n k M0 M )) (PreH32 : (found = 0)) (PreH33 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 k M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition rank_mod_gmp_return_wit_4 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (0 <= ((pivot * cols ) + col ))) (PreH24 : (((pivot * cols ) + col ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 0)) (PreH34 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 k M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (found = 0)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot <= n)) (PreH19 : (0 <= col)) (PreH20 : (col <= n)) (PreH21 : (0 <= found)) (PreH22 : (found <= 1)) (PreH23 : (0 <= ((pivot * cols ) + col ))) (PreH24 : (((pivot * cols ) + col ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH28 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH29 : (rep_matrix l n cols M0 )) (PreH30 : (mat_mod zp n cols M0 )) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (rank_inv_mod zp n k M0 M )) (PreH33 : (found = 0)) (PreH34 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 k M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition rank_mod_gmp_partial_solve_wit_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z) (found: Z)  (PreH1 : (col <> n)) (PreH2 : (found = 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot <= n)) (PreH20 : (0 <= col)) (PreH21 : (col <= n)) (PreH22 : (0 <= found)) (PreH23 : (found <= 1)) (PreH24 : (0 <= ((pivot * cols ) + col ))) (PreH25 : (((pivot * cols ) + col ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + col ))) (PreH29 : (((pivot * cols ) + col ) <= INT_MAX)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (rank_inv_mod zp n k M0 M )) (PreH34 : (found = 0)) (PreH35 : (search_submatrix_zero_prefix_mod n k pivot col M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (col <> n) ”
  &&  “ (found = 0) ”
  &&  “ (pivot < n) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot <= n) ”
  &&  “ (0 <= col) ”
  &&  “ (col <= n) ”
  &&  “ (0 <= found) ”
  &&  “ (found <= 1) ”
  &&  “ (0 <= ((pivot * cols ) + col )) ”
  &&  “ (((pivot * cols ) + col ) < (n * cols )) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + col )) ”
  &&  “ (((pivot * cols ) + col ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  “ (found = 0) ”
  &&  “ (search_submatrix_zero_prefix_mod n k pivot col M ) ”
  &&  (store_Z (aug + (((pivot * cols ) + col ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) )
  **  (mpz_missing_i aug ((pivot * cols ) + col ) 0 (n * cols ) lcur )
  **  (store_Z p zp )
.

Definition rank_mod_gmp_partial_solve_wit_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (col: Z)  (PreH1 : (pivot <> k)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (k <= pivot)) (PreH17 : (pivot < n)) (PreH18 : (k <= col)) (PreH19 : (col < n)) (PreH20 : (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (rep_matrix lcur n (n + 1 ) M )) (PreH24 : (rank_inv_mod zp n k M0 M )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
|--
  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix lcur n (n + 1 ) M ) ”
  &&  “ (pivot <> k) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (k <= col) ”
  &&  “ (col < n) ”
  &&  “ (((@Znth Z) (((pivot * cols ) + col )) (lcur) (0)) <> 0) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur n (n + 1 ) M ) ”
  &&  “ (rank_inv_mod zp n k M0 M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
.

Definition rank_mod_gmp_partial_solve_wit_3 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M: matrix) (Mswap: matrix) (lswap: (@list Z)) (cols: Z) (k: Z) (col: Z)  (PreH1 : (col <> k)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= k)) (PreH15 : (k < n)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix lswap n (n + 1 ) Mswap )) (PreH21 : (mat_mod zp n (n + 1 ) Mswap )) (PreH22 : (rank_inv_mod zp n k M0 Mswap )) (PreH23 : (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0)),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lswap )
|--
  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix lswap n (n + 1 ) Mswap ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mswap ) ”
  &&  “ (col <> k) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lswap n (n + 1 ) Mswap ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mswap ) ”
  &&  “ (rank_inv_mod zp n k M0 Mswap ) ”
  &&  “ (((@Znth Z) (((k * cols ) + col )) (lswap) (0)) <> 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lswap )
.

Definition rank_mod_gmp_partial_solve_wit_4 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (cols = (n + 1 ))) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * cols ))) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (0 <= ((k * cols ) + k ))) (PreH14 : (((k * cols ) + k ) < (n * cols ))) (PreH15 : (INT_MIN <= (k * cols ))) (PreH16 : ((k * cols ) <= INT_MAX)) (PreH17 : (INT_MIN <= ((k * cols ) + k ))) (PreH18 : (((k * cols ) + k ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH24 : (mat_mod zp n cols M1 )) (PreH25 : (rank_inv_mod zp n k M0 M1 )) (PreH26 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
.

Definition rank_mod_gmp_partial_solve_wit_5 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= ((k * cols ) + k ))) (PreH15 : (((k * cols ) + k ) < (n * cols ))) (PreH16 : (INT_MIN <= (k * cols ))) (PreH17 : ((k * cols ) <= INT_MAX)) (PreH18 : (INT_MIN <= ((k * cols ) + k ))) (PreH19 : (((k * cols ) + k ) <= INT_MAX)) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (rep_matrix l n cols M0 )) (PreH23 : (mat_mod zp n cols M0 )) (PreH24 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH25 : (mat_mod zp n cols M1 )) (PreH26 : (rank_inv_mod zp n k M0 M1 )) (PreH27 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
.

Definition rank_mod_gmp_partial_solve_wit_6 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * cols ))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (0 <= ((k * cols ) + k ))) (PreH15 : (((k * cols ) + k ) < (n * cols ))) (PreH16 : (INT_MIN <= (k * cols ))) (PreH17 : ((k * cols ) <= INT_MAX)) (PreH18 : (INT_MIN <= ((k * cols ) + k ))) (PreH19 : (((k * cols ) + k ) <= INT_MAX)) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (rep_matrix l n cols M0 )) (PreH23 : (mat_mod zp n cols M0 )) (PreH24 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH25 : (mat_mod zp n cols M1 )) (PreH26 : (rank_inv_mod zp n k M0 M1 )) (PreH27 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
.

Definition rank_mod_gmp_partial_solve_wit_7 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= ((k * cols ) + k ))) (PreH16 : (((k * cols ) + k ) < (n * cols ))) (PreH17 : (INT_MIN <= (k * cols ))) (PreH18 : ((k * cols ) <= INT_MAX)) (PreH19 : (INT_MIN <= ((k * cols ) + k ))) (PreH20 : (((k * cols ) + k ) <= INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (rep_matrix l n cols M0 )) (PreH24 : (mat_mod zp n cols M0 )) (PreH25 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH26 : (mat_mod zp n cols M1 )) (PreH27 : (rank_inv_mod zp n k M0 M1 )) (PreH28 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
.

Definition rank_mod_gmp_partial_solve_wit_8 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (0 <= ((k * cols ) + k ))) (PreH16 : (((k * cols ) + k ) < (n * cols ))) (PreH17 : (INT_MIN <= (k * cols ))) (PreH18 : ((k * cols ) <= INT_MAX)) (PreH19 : (INT_MIN <= ((k * cols ) + k ))) (PreH20 : (((k * cols ) + k ) <= INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (rep_matrix l n cols M0 )) (PreH24 : (mat_mod zp n cols M0 )) (PreH25 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH26 : (mat_mod zp n cols M1 )) (PreH27 : (rank_inv_mod zp n k M0 M1 )) (PreH28 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
.

Definition rank_mod_gmp_partial_solve_wit_9 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= ((k * cols ) + k ))) (PreH17 : (((k * cols ) + k ) < (n * cols ))) (PreH18 : (INT_MIN <= (k * cols ))) (PreH19 : ((k * cols ) <= INT_MAX)) (PreH20 : (INT_MIN <= ((k * cols ) + k ))) (PreH21 : (((k * cols ) + k ) <= INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (rep_matrix l n cols M0 )) (PreH25 : (mat_mod zp n cols M0 )) (PreH26 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH27 : (mat_mod zp n cols M1 )) (PreH28 : (rank_inv_mod zp n k M0 M1 )) (PreH29 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
.

Definition rank_mod_gmp_partial_solve_wit_10 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= ((k * cols ) + k ))) (PreH17 : (((k * cols ) + k ) < (n * cols ))) (PreH18 : (INT_MIN <= (k * cols ))) (PreH19 : ((k * cols ) <= INT_MAX)) (PreH20 : (INT_MIN <= ((k * cols ) + k ))) (PreH21 : (((k * cols ) + k ) <= INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (rep_matrix l n cols M0 )) (PreH25 : (mat_mod zp n cols M0 )) (PreH26 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH27 : (mat_mod zp n cols M1 )) (PreH28 : (rank_inv_mod zp n k M0 M1 )) (PreH29 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  (store_Z retval 0 )
  **  (store_Z (aug + (((k * cols ) + k ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_missing_i aug ((k * cols ) + k ) 0 (n * cols ) l1 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z p zp )
.

Definition rank_mod_gmp_partial_solve_wit_11_pure :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= ((k * cols ) + k ))) (PreH17 : (((k * cols ) + k ) < (n * cols ))) (PreH18 : (INT_MIN <= (k * cols ))) (PreH19 : ((k * cols ) <= INT_MAX)) (PreH20 : (INT_MIN <= ((k * cols ) + k ))) (PreH21 : (((k * cols ) + k ) <= INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (rep_matrix l n cols M0 )) (PreH25 : (mat_mod zp n cols M0 )) (PreH26 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH27 : (mat_mod zp n cols M1 )) (PreH28 : (rank_inv_mod zp n k M0 M1 )) (PreH29 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  ((( &( "factor" ) )) # Ptr  |-> retval_3)
  **  ((( &( "inv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "pv" ) )) # Ptr  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
|--
  “ (((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) < zp) ”
  &&  “ (0 < ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0))) ”
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (cols >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (p <> 0)) (PreH12 : (cols = (n + 1 ))) (PreH13 : (cols = (n + 1 ))) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * cols ))) (PreH19 : ((n * cols ) <= INT_MAX)) (PreH20 : (0 <= (n * (n + 1 ) ))) (PreH21 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH22 : (0 <= ((k * cols ) + k ))) (PreH23 : (((k * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (k * cols ))) (PreH25 : ((k * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((k * cols ) + k ))) (PreH27 : (((k * cols ) + k ) <= INT_MAX)) (PreH28 : (0 <= k)) (PreH29 : (k < n)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH33 : (mat_mod zp n cols M1 )) (PreH34 : (rank_inv_mod zp n k M0 M1 )) (PreH35 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  ((( &( "factor" ) )) # Ptr  |-> retval_3)
  **  ((( &( "inv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "pv" ) )) # Ptr  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
|--
  “ (0 < ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) < zp) ”
).

Definition rank_mod_gmp_partial_solve_wit_11_pure_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (cols >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (p <> 0)) (PreH12 : (cols = (n + 1 ))) (PreH13 : (cols = (n + 1 ))) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * cols ))) (PreH19 : ((n * cols ) <= INT_MAX)) (PreH20 : (0 <= (n * (n + 1 ) ))) (PreH21 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH22 : (0 <= ((k * cols ) + k ))) (PreH23 : (((k * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (k * cols ))) (PreH25 : ((k * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((k * cols ) + k ))) (PreH27 : (((k * cols ) + k ) <= INT_MAX)) (PreH28 : (0 <= k)) (PreH29 : (k < n)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH33 : (mat_mod zp n cols M1 )) (PreH34 : (rank_inv_mod zp n k M0 M1 )) (PreH35 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  ((( &( "factor" ) )) # Ptr  |-> retval_3)
  **  ((( &( "inv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "pv" ) )) # Ptr  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
|--
  “ (0 < ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0))) ”
.

Definition rank_mod_gmp_partial_solve_wit_11_pure_split_goal_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (k <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (k >= INT_MIN)) (PreH5 : (cols >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (retval_3 <> 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (retval <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (p <> 0)) (PreH12 : (cols = (n + 1 ))) (PreH13 : (cols = (n + 1 ))) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * cols ))) (PreH19 : ((n * cols ) <= INT_MAX)) (PreH20 : (0 <= (n * (n + 1 ) ))) (PreH21 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH22 : (0 <= ((k * cols ) + k ))) (PreH23 : (((k * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (k * cols ))) (PreH25 : ((k * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((k * cols ) + k ))) (PreH27 : (((k * cols ) + k ) <= INT_MAX)) (PreH28 : (0 <= k)) (PreH29 : (k < n)) (PreH30 : (rep_matrix l n cols M0 )) (PreH31 : (mat_mod zp n cols M0 )) (PreH32 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH33 : (mat_mod zp n cols M1 )) (PreH34 : (rank_inv_mod zp n k M0 M1 )) (PreH35 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  ((( &( "factor" ) )) # Ptr  |-> retval_3)
  **  ((( &( "inv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "pv" ) )) # Ptr  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
|--
  “ (((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) < zp) ”
.

Definition rank_mod_gmp_partial_solve_wit_11_aux :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= ((k * cols ) + k ))) (PreH17 : (((k * cols ) + k ) < (n * cols ))) (PreH18 : (INT_MIN <= (k * cols ))) (PreH19 : ((k * cols ) <= INT_MAX)) (PreH20 : (INT_MIN <= ((k * cols ) + k ))) (PreH21 : (((k * cols ) + k ) <= INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (rep_matrix l n cols M0 )) (PreH25 : (mat_mod zp n cols M0 )) (PreH26 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH27 : (mat_mod zp n cols M1 )) (PreH28 : (rank_inv_mod zp n k M0 M1 )) (PreH29 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0)),
  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z p zp )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) < zp) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) <> 0) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z retval ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval_3 0 )
.

Definition rank_mod_gmp_partial_solve_wit_11 := rank_mod_gmp_partial_solve_wit_11_pure -> rank_mod_gmp_partial_solve_wit_11_aux.

Definition rank_mod_gmp_partial_solve_wit_12 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= zinv)) (PreH19 : (zinv < zp)) (PreH20 : (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv )) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH24 : (mat_mod zp n (n + 1 ) M1 )) (PreH25 : (rank_inv_mod zp n k M0 M1 )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor 0 )
  **  (mpz_array aug (n * (n + 1 ) ) l1 )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M1 ) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv ) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M1 ) ”
  &&  “ (rank_inv_mod zp n k M0 M1 ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l1 )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z factor 0 )
.

Definition rank_mod_gmp_partial_solve_wit_13 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= ((i * cols ) + k ))) (PreH23 : (((i * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + k ))) (PreH27 : (((i * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l n cols M0 )) (PreH29 : (mat_mod zp n cols M0 )) (PreH30 : (rep_matrix lcur2 n cols Mcur )) (PreH31 : (mat_mod zp n cols Mcur )) (PreH32 : (rank_inv_mod zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
|--
  “ (i <> k) ”
  &&  “ (i < n) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2 n cols Mcur ) ”
  &&  “ (mat_mod zp n cols Mcur ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur ) ”
  &&  (store_Z factor zfactor )
  **  (store_Z (aug + (((i * cols ) + k ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (mpz_missing_i aug ((i * cols ) + k ) 0 (n * cols ) lcur2 )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
.

Definition rank_mod_gmp_partial_solve_wit_14 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <> k)) (PreH21 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH22 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH23 : (rep_matrix l n cols M0 )) (PreH24 : (mat_mod zp n cols M0 )) (PreH25 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH26 : (mat_mod zp n (n + 1 ) Mcur )) (PreH27 : (rank_inv_mod zp n k M0 Mcur )) (PreH28 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <> k) ”
  &&  “ (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0))) ”
  &&  “ (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2 n (n + 1 ) Mcur ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mcur ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur ) ”
  &&  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
.

Definition rank_mod_gmp_partial_solve_wit_15 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (i <> k)) (PreH24 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH25 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH26 : (rep_matrix l n cols M0 )) (PreH27 : (mat_mod zp n cols M0 )) (PreH28 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH29 : (mat_mod zp n (n + 1 ) Mcur )) (PreH30 : (rank_inv_mod zp n k M0 Mcur )) (PreH31 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (k <> i) ”
  &&  “ (0 <= ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0))) ”
  &&  “ (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) < zp) ”
  &&  “ (rep_matrix lcur2 n (n + 1 ) Mcur ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mcur ) ”
  &&  “ (retval <> 0) ”
  &&  “ (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) > 0) ”
  &&  “ (retval = 1) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <> k) ”
  &&  “ (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0))) ”
  &&  “ (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lcur2 n (n + 1 ) Mcur ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mcur ) ”
  &&  “ (rank_inv_mod zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur ) ”
  &&  (store_Z p zp )
  **  (store_Z factor ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
.

Definition rank_mod_gmp_partial_solve_wit_16 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (zfactor3: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix ldone n cols Mdone )) (PreH21 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor3 )
  **  (mpz_array aug (n * cols ) ldone )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  (store_Z factor zfactor3 )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) ldone )
.

Definition rank_mod_gmp_partial_solve_wit_17 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix ldone n cols Mdone )) (PreH21 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) ldone )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) ldone )
.

Definition rank_mod_gmp_partial_solve_wit_18 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix ldone n cols Mdone )) (PreH21 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) ldone )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  (store_Z inv zinv )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_array aug (n * cols ) ldone )
.

Definition rank_mod_gmp_partial_solve_wit_19 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix ldone n cols Mdone )) (PreH21 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_array aug (n * cols ) ldone )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_array aug (n * cols ) ldone )
.

Definition rank_mod_gmp_partial_solve_wit_20 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (l1: (@list Z)) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix ldone n cols Mdone )) (PreH21 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_array aug (n * cols ) ldone )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  (store_Z pv ((@Znth Z) (((k * (n + 1 ) ) + k )) (l1) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
.

Definition rank_mod_gmp_partial_solve_wit_21 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (pv <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (factor <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (rep_matrix ldone n cols Mdone )) (PreH21 : (rank_inv_mod zp n (k + 1 ) M0 Mdone )),
  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
|--
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (rank_inv_mod zp n (k + 1 ) M0 Mdone ) ”
  &&  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_rank_mod_gmp_safety_wit_1 : rank_mod_gmp_safety_wit_1.
Axiom proof_of_rank_mod_gmp_safety_wit_2 : rank_mod_gmp_safety_wit_2.
Axiom proof_of_rank_mod_gmp_safety_wit_3 : rank_mod_gmp_safety_wit_3.
Axiom proof_of_rank_mod_gmp_safety_wit_4 : rank_mod_gmp_safety_wit_4.
Axiom proof_of_rank_mod_gmp_safety_wit_5 : rank_mod_gmp_safety_wit_5.
Axiom proof_of_rank_mod_gmp_safety_wit_6 : rank_mod_gmp_safety_wit_6.
Axiom proof_of_rank_mod_gmp_safety_wit_7 : rank_mod_gmp_safety_wit_7.
Axiom proof_of_rank_mod_gmp_safety_wit_8 : rank_mod_gmp_safety_wit_8.
Axiom proof_of_rank_mod_gmp_safety_wit_9 : rank_mod_gmp_safety_wit_9.
Axiom proof_of_rank_mod_gmp_safety_wit_10 : rank_mod_gmp_safety_wit_10.
Axiom proof_of_rank_mod_gmp_safety_wit_11 : rank_mod_gmp_safety_wit_11.
Axiom proof_of_rank_mod_gmp_safety_wit_12 : rank_mod_gmp_safety_wit_12.
Axiom proof_of_rank_mod_gmp_safety_wit_13 : rank_mod_gmp_safety_wit_13.
Axiom proof_of_rank_mod_gmp_safety_wit_14 : rank_mod_gmp_safety_wit_14.
Axiom proof_of_rank_mod_gmp_safety_wit_15 : rank_mod_gmp_safety_wit_15.
Axiom proof_of_rank_mod_gmp_safety_wit_16 : rank_mod_gmp_safety_wit_16.
Axiom proof_of_rank_mod_gmp_safety_wit_17 : rank_mod_gmp_safety_wit_17.
Axiom proof_of_rank_mod_gmp_safety_wit_18 : rank_mod_gmp_safety_wit_18.
Axiom proof_of_rank_mod_gmp_safety_wit_19 : rank_mod_gmp_safety_wit_19.
Axiom proof_of_rank_mod_gmp_safety_wit_20 : rank_mod_gmp_safety_wit_20.
Axiom proof_of_rank_mod_gmp_safety_wit_21 : rank_mod_gmp_safety_wit_21.
Axiom proof_of_rank_mod_gmp_safety_wit_22 : rank_mod_gmp_safety_wit_22.
Axiom proof_of_rank_mod_gmp_safety_wit_23 : rank_mod_gmp_safety_wit_23.
Axiom proof_of_rank_mod_gmp_safety_wit_24 : rank_mod_gmp_safety_wit_24.
Axiom proof_of_rank_mod_gmp_safety_wit_25 : rank_mod_gmp_safety_wit_25.
Axiom proof_of_rank_mod_gmp_safety_wit_26 : rank_mod_gmp_safety_wit_26.
Axiom proof_of_rank_mod_gmp_safety_wit_27 : rank_mod_gmp_safety_wit_27.
Axiom proof_of_rank_mod_gmp_safety_wit_28 : rank_mod_gmp_safety_wit_28.
Axiom proof_of_rank_mod_gmp_safety_wit_29 : rank_mod_gmp_safety_wit_29.
Axiom proof_of_rank_mod_gmp_safety_wit_30 : rank_mod_gmp_safety_wit_30.
Axiom proof_of_rank_mod_gmp_safety_wit_31 : rank_mod_gmp_safety_wit_31.
Axiom proof_of_rank_mod_gmp_safety_wit_32 : rank_mod_gmp_safety_wit_32.
Axiom proof_of_rank_mod_gmp_safety_wit_33 : rank_mod_gmp_safety_wit_33.
Axiom proof_of_rank_mod_gmp_safety_wit_34 : rank_mod_gmp_safety_wit_34.
Axiom proof_of_rank_mod_gmp_safety_wit_35 : rank_mod_gmp_safety_wit_35.
Axiom proof_of_rank_mod_gmp_safety_wit_36 : rank_mod_gmp_safety_wit_36.
Axiom proof_of_rank_mod_gmp_safety_wit_37 : rank_mod_gmp_safety_wit_37.
Axiom proof_of_rank_mod_gmp_safety_wit_38 : rank_mod_gmp_safety_wit_38.
Axiom proof_of_rank_mod_gmp_safety_wit_39 : rank_mod_gmp_safety_wit_39.
Axiom proof_of_rank_mod_gmp_safety_wit_40 : rank_mod_gmp_safety_wit_40.
Axiom proof_of_rank_mod_gmp_safety_wit_41 : rank_mod_gmp_safety_wit_41.
Axiom proof_of_rank_mod_gmp_safety_wit_42 : rank_mod_gmp_safety_wit_42.
Axiom proof_of_rank_mod_gmp_safety_wit_43 : rank_mod_gmp_safety_wit_43.
Axiom proof_of_rank_mod_gmp_safety_wit_44 : rank_mod_gmp_safety_wit_44.
Axiom proof_of_rank_mod_gmp_safety_wit_45 : rank_mod_gmp_safety_wit_45.
Axiom proof_of_rank_mod_gmp_safety_wit_46 : rank_mod_gmp_safety_wit_46.
Axiom proof_of_rank_mod_gmp_safety_wit_47 : rank_mod_gmp_safety_wit_47.
Axiom proof_of_rank_mod_gmp_safety_wit_48 : rank_mod_gmp_safety_wit_48.
Axiom proof_of_rank_mod_gmp_safety_wit_49 : rank_mod_gmp_safety_wit_49.
Axiom proof_of_rank_mod_gmp_safety_wit_50 : rank_mod_gmp_safety_wit_50.
Axiom proof_of_rank_mod_gmp_safety_wit_51 : rank_mod_gmp_safety_wit_51.
Axiom proof_of_rank_mod_gmp_safety_wit_52 : rank_mod_gmp_safety_wit_52.
Axiom proof_of_rank_mod_gmp_safety_wit_53 : rank_mod_gmp_safety_wit_53.
Axiom proof_of_rank_mod_gmp_safety_wit_54 : rank_mod_gmp_safety_wit_54.
Axiom proof_of_rank_mod_gmp_safety_wit_55 : rank_mod_gmp_safety_wit_55.
Axiom proof_of_rank_mod_gmp_safety_wit_56 : rank_mod_gmp_safety_wit_56.
Axiom proof_of_rank_mod_gmp_safety_wit_57 : rank_mod_gmp_safety_wit_57.
Axiom proof_of_rank_mod_gmp_safety_wit_58 : rank_mod_gmp_safety_wit_58.
Axiom proof_of_rank_mod_gmp_safety_wit_59 : rank_mod_gmp_safety_wit_59.
Axiom proof_of_rank_mod_gmp_safety_wit_60 : rank_mod_gmp_safety_wit_60.
Axiom proof_of_rank_mod_gmp_entail_wit_1 : rank_mod_gmp_entail_wit_1.
Axiom proof_of_rank_mod_gmp_entail_wit_2 : rank_mod_gmp_entail_wit_2.
Axiom proof_of_rank_mod_gmp_entail_wit_3_1 : rank_mod_gmp_entail_wit_3_1.
Axiom proof_of_rank_mod_gmp_entail_wit_3_2 : rank_mod_gmp_entail_wit_3_2.
Axiom proof_of_rank_mod_gmp_entail_wit_3_3 : rank_mod_gmp_entail_wit_3_3.
Axiom proof_of_rank_mod_gmp_entail_wit_3_4 : rank_mod_gmp_entail_wit_3_4.
Axiom proof_of_rank_mod_gmp_entail_wit_3_5 : rank_mod_gmp_entail_wit_3_5.
Axiom proof_of_rank_mod_gmp_entail_wit_4 : rank_mod_gmp_entail_wit_4.
Axiom proof_of_rank_mod_gmp_entail_wit_5 : rank_mod_gmp_entail_wit_5.
Axiom proof_of_rank_mod_gmp_entail_wit_6_1 : rank_mod_gmp_entail_wit_6_1.
Axiom proof_of_rank_mod_gmp_entail_wit_6_2 : rank_mod_gmp_entail_wit_6_2.
Axiom proof_of_rank_mod_gmp_entail_wit_7 : rank_mod_gmp_entail_wit_7.
Axiom proof_of_rank_mod_gmp_entail_wit_8_1 : rank_mod_gmp_entail_wit_8_1.
Axiom proof_of_rank_mod_gmp_entail_wit_8_2 : rank_mod_gmp_entail_wit_8_2.
Axiom proof_of_rank_mod_gmp_entail_wit_9 : rank_mod_gmp_entail_wit_9.
Axiom proof_of_rank_mod_gmp_entail_wit_10 : rank_mod_gmp_entail_wit_10.
Axiom proof_of_rank_mod_gmp_entail_wit_11 : rank_mod_gmp_entail_wit_11.
Axiom proof_of_rank_mod_gmp_entail_wit_12 : rank_mod_gmp_entail_wit_12.
Axiom proof_of_rank_mod_gmp_entail_wit_13_1 : rank_mod_gmp_entail_wit_13_1.
Axiom proof_of_rank_mod_gmp_entail_wit_13_2 : rank_mod_gmp_entail_wit_13_2.
Axiom proof_of_rank_mod_gmp_entail_wit_13_3 : rank_mod_gmp_entail_wit_13_3.
Axiom proof_of_rank_mod_gmp_entail_wit_14_1 : rank_mod_gmp_entail_wit_14_1.
Axiom proof_of_rank_mod_gmp_entail_wit_14_2 : rank_mod_gmp_entail_wit_14_2.
Axiom proof_of_rank_mod_gmp_entail_wit_15 : rank_mod_gmp_entail_wit_15.
Axiom proof_of_rank_mod_gmp_entail_wit_16 : rank_mod_gmp_entail_wit_16.
Axiom proof_of_rank_mod_gmp_entail_wit_17 : rank_mod_gmp_entail_wit_17.
Axiom proof_of_rank_mod_gmp_return_wit_1 : rank_mod_gmp_return_wit_1.
Axiom proof_of_rank_mod_gmp_return_wit_2 : rank_mod_gmp_return_wit_2.
Axiom proof_of_rank_mod_gmp_return_wit_3 : rank_mod_gmp_return_wit_3.
Axiom proof_of_rank_mod_gmp_return_wit_4 : rank_mod_gmp_return_wit_4.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_1 : rank_mod_gmp_partial_solve_wit_1.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_2 : rank_mod_gmp_partial_solve_wit_2.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_3 : rank_mod_gmp_partial_solve_wit_3.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_4 : rank_mod_gmp_partial_solve_wit_4.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_5 : rank_mod_gmp_partial_solve_wit_5.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_6 : rank_mod_gmp_partial_solve_wit_6.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_7 : rank_mod_gmp_partial_solve_wit_7.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_8 : rank_mod_gmp_partial_solve_wit_8.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_9 : rank_mod_gmp_partial_solve_wit_9.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_10 : rank_mod_gmp_partial_solve_wit_10.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_11_pure : rank_mod_gmp_partial_solve_wit_11_pure.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_11 : rank_mod_gmp_partial_solve_wit_11.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_12 : rank_mod_gmp_partial_solve_wit_12.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_13 : rank_mod_gmp_partial_solve_wit_13.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_14 : rank_mod_gmp_partial_solve_wit_14.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_15 : rank_mod_gmp_partial_solve_wit_15.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_16 : rank_mod_gmp_partial_solve_wit_16.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_17 : rank_mod_gmp_partial_solve_wit_17.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_18 : rank_mod_gmp_partial_solve_wit_18.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_19 : rank_mod_gmp_partial_solve_wit_19.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_20 : rank_mod_gmp_partial_solve_wit_20.
Axiom proof_of_rank_mod_gmp_partial_solve_wit_21 : rank_mod_gmp_partial_solve_wit_21.

End VC_Correct.
