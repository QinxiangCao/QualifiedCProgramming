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
Module gauss_solve_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (M0: matrix),
ALL (l: (@list Z)),
ALL (lx: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), (_ as x)))) =>
  (“ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array x n lx )))
  (fun '((_ as n), ((_ as p), ((_ as aug), (_ as x)))) retval =>
(orp
  (EX (M2: matrix)  (l2: (@list Z))  (lx2: (@list Z))  (X: vector) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval = 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 ))
  (EX (M2_2: matrix)  (l2_2: (@list Z))  (lx2_2: (@list Z))  (X_2: vector) ,
  “ (rep_matrix l2_2 n (n + 1 ) M2_2 ) ”
  &&  “ (retval = 1) ”
  &&  “ (rep_vector lx2_2 n X_2 ) ”
  &&  “ (gauss_success zp n M0 X_2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2_2 )
  **  (mpz_array x n lx2_2 ))))
  F.
End gauss_solve_mod_gmp.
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
Module gauss_solve_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "gauss_solve_mod_gmp" ) ) Specs.gauss_solve_mod_gmp.low_level_spec.
End gauss_solve_mod_gmp.
Module row_elim_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_elim_mod_gmp" ) ) Specs.row_elim_mod_gmp.low_level_spec.
End row_elim_mod_gmp.
Module row_scale_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_scale_mod_gmp" ) ) Specs.row_scale_mod_gmp.low_level_spec.
End row_scale_mod_gmp.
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

(*----- Function gauss_solve_mod_gmp -----*)

Definition gauss_solve_mod_gmp_safety_wit_1 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (((@Zlength Z) (lx)) = n)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array x n lx )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_2 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (((@Zlength Z) (lx)) = n)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array x n lx )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gauss_solve_mod_gmp_safety_wit_3 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (((@Zlength Z) (lx)) = n)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_4 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k <= n)) (PreH21 : (rep_matrix lcur n cols M )) (PreH22 : (gauss_inv zp n k M0 M )),
  ((( &( "ps" ) )) # Int  |->_)
  **  ((( &( "pivot" ) )) # Int  |-> k)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_5 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= ((pivot * cols ) + k ))) (PreH24 : (((pivot * cols ) + k ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH29 : (ps = 1)) (PreH30 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (gauss_inv zp n k M0 M )) (PreH33 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_6 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= ((pivot * cols ) + k ))) (PreH24 : (((pivot * cols ) + k ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH29 : (ps = (-1))) (PreH30 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (gauss_inv zp n k M0 M )) (PreH33 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_7 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (pivot >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH28 : (ps = 0)) (PreH29 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (gauss_inv zp n k M0 M )) (PreH32 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_8 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (pivot >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH28 : (ps = 1)) (PreH29 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (gauss_inv zp n k M0 M )) (PreH32 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_9 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (pivot >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH28 : (ps = 1)) (PreH29 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (gauss_inv zp n k M0 M )) (PreH32 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_10 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (pivot >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH28 : (ps = (-1))) (PreH29 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (gauss_inv zp n k M0 M )) (PreH32 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_11 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (pivot >= n)) (PreH24 : (INT_MIN <= (pivot * cols ))) (PreH25 : ((pivot * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH28 : (ps = (-1))) (PreH29 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH30 : (rep_matrix lcur n cols M )) (PreH31 : (gauss_inv zp n k M0 M )) (PreH32 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_12 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= ((pivot * cols ) + k ))) (PreH24 : (((pivot * cols ) + k ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH29 : (ps = (-1))) (PreH30 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (gauss_inv zp n k M0 M )) (PreH33 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_13 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= ((pivot * cols ) + k ))) (PreH24 : (((pivot * cols ) + k ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH29 : (ps = 1)) (PreH30 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (gauss_inv zp n k M0 M )) (PreH33 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_14 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot <= n)) (PreH23 : (0 <= ((pivot * cols ) + k ))) (PreH24 : (((pivot * cols ) + k ) < (n * cols ))) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH29 : (ps = 0)) (PreH30 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (gauss_inv zp n k M0 M )) (PreH33 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_15 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (ps = 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (0 <= ((pivot * cols ) + k ))) (PreH25 : (((pivot * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH29 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH30 : (ps = (-1))) (PreH31 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (gauss_inv zp n k M0 M )) (PreH34 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_16 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (ps = 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (0 <= ((pivot * cols ) + k ))) (PreH25 : (((pivot * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH29 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH30 : (ps = 1)) (PreH31 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (gauss_inv zp n k M0 M )) (PreH34 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_17 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (ps <> 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (0 <= ((pivot * cols ) + k ))) (PreH25 : (((pivot * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH29 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH30 : (ps = 0)) (PreH31 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (gauss_inv zp n k M0 M )) (PreH34 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_18 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (ps = 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (0 <= ((pivot * cols ) + k ))) (PreH25 : (((pivot * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH29 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH30 : (ps = 0)) (PreH31 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (gauss_inv zp n k M0 M )) (PreH34 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "pidx" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (((pivot * cols ) + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((pivot * cols ) + k )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_19 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (ps = 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (0 <= ((pivot * cols ) + k ))) (PreH25 : (((pivot * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH29 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH30 : (ps = 0)) (PreH31 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (gauss_inv zp n k M0 M )) (PreH34 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "pidx" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot * cols )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_20 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) < 0)) (PreH2 : (retval = (-1))) (PreH3 : (ps = 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = 0)) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + k ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> retval)
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_21 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) = 0)) (PreH2 : (retval = 0)) (PreH3 : (ps = 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = 0)) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + k ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> retval)
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_22 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) > 0)) (PreH2 : (retval = 1)) (PreH3 : (ps = 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = 0)) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + k ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> retval)
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_23 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (ps = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot <= n)) (PreH27 : (0 <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH32 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH33 : (ps = 0)) (PreH34 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (gauss_inv zp n k M0 M )) (PreH37 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + k ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> retval)
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_24 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (ps = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot <= n)) (PreH27 : (0 <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH32 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH33 : (ps = 0)) (PreH34 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (gauss_inv zp n k M0 M )) (PreH37 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + k ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> retval)
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_25 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (ps = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot <= n)) (PreH27 : (0 <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH32 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH33 : (ps = 0)) (PreH34 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (gauss_inv zp n k M0 M )) (PreH37 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + k ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> retval)
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_26 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (ps = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot <= n)) (PreH27 : (0 <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH32 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH33 : (ps = 0)) (PreH34 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (gauss_inv zp n k M0 M )) (PreH37 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + k ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> retval)
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_27 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (ps = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot <= n)) (PreH27 : (0 <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH32 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH33 : (ps = 0)) (PreH34 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (gauss_inv zp n k M0 M )) (PreH37 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  ((( &( "pidx" ) )) # Int  |-> ((pivot * cols ) + k ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> retval)
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gauss_solve_mod_gmp_safety_wit_28 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot <> n)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (pivot >= n)) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH29 : (ps = 0)) (PreH30 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (gauss_inv zp n k M0 M )) (PreH33 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_29 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot <> n)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (0 <= ((pivot * cols ) + k ))) (PreH25 : (((pivot * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH29 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH30 : (ps = 0)) (PreH31 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (gauss_inv zp n k M0 M )) (PreH34 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_30 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = n)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (0 <= ((pivot * cols ) + k ))) (PreH25 : (((pivot * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH29 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH30 : (ps = 0)) (PreH31 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (gauss_inv zp n k M0 M )) (PreH34 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_31 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = n)) (PreH2 : (ps <> 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot <= n)) (PreH25 : (0 <= ((pivot * cols ) + k ))) (PreH26 : (((pivot * cols ) + k ) < (n * cols ))) (PreH27 : (INT_MIN <= (pivot * cols ))) (PreH28 : ((pivot * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH30 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH31 : (ps = 1)) (PreH32 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH33 : (rep_matrix lcur n cols M )) (PreH34 : (gauss_inv zp n k M0 M )) (PreH35 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_32 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = n)) (PreH2 : (ps <> 0)) (PreH3 : (pivot < n)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot <= n)) (PreH25 : (0 <= ((pivot * cols ) + k ))) (PreH26 : (((pivot * cols ) + k ) < (n * cols ))) (PreH27 : (INT_MIN <= (pivot * cols ))) (PreH28 : ((pivot * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH30 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH31 : (ps = (-1))) (PreH32 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH33 : (rep_matrix lcur n cols M )) (PreH34 : (gauss_inv zp n k M0 M )) (PreH35 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_33 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = n)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (pivot >= n)) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH29 : (ps = 0)) (PreH30 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (gauss_inv zp n k M0 M )) (PreH33 : (pivot_search_zero_prefix n k pivot M )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "ps" ) )) # Int  |-> ps)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_34 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps_p_v: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= ((k * cols ) + k ))) (PreH26 : (((k * cols ) + k ) < (n * cols ))) (PreH27 : (INT_MIN <= (k * cols ))) (PreH28 : ((k * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((k * cols ) + k ))) (PreH30 : (((k * cols ) + k ) <= INT_MAX)) (PreH31 : (rep_matrix l1 n cols M1 )) (PreH32 : (mat_mod zp n cols M1 )) (PreH33 : (gauss_inv zp n k M0 M1 )) (PreH34 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH35 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((( &( "factor" ) )) # Ptr  |-> retval_3)
  **  ((( &( "inv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "pv" ) )) # Ptr  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k * cols ) + k )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_35 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps_p_v: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= ((k * cols ) + k ))) (PreH26 : (((k * cols ) + k ) < (n * cols ))) (PreH27 : (INT_MIN <= (k * cols ))) (PreH28 : ((k * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((k * cols ) + k ))) (PreH30 : (((k * cols ) + k ) <= INT_MAX)) (PreH31 : (rep_matrix l1 n cols M1 )) (PreH32 : (mat_mod zp n cols M1 )) (PreH33 : (gauss_inv zp n k M0 M1 )) (PreH34 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH35 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  ((( &( "factor" ) )) # Ptr  |-> retval_3)
  **  ((( &( "inv" ) )) # Ptr  |-> retval_2)
  **  ((( &( "pv" ) )) # Ptr  |-> retval)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ ((k * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k * cols )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_36 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (l2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (ps_p_v: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= zinv)) (PreH26 : (zinv < zp)) (PreH27 : (rep_matrix l2 n cols M2 )) (PreH28 : (mat_mod zp n cols M2 )) (PreH29 : (gauss_inv zp n k M0 M2 )) (PreH30 : (pivot_column_prefix_ready zp n k 0 M2 )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor 0 )
  **  (mpz_array aug (n * cols ) l2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_37 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot < n)) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (i >= n)) (PreH29 : (INT_MIN <= (i * cols ))) (PreH30 : ((i * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((i * cols ) + k ))) (PreH32 : (((i * cols ) + k ) <= INT_MAX)) (PreH33 : (rep_matrix lcur2 n cols Mcur )) (PreH34 : (mat_mod zp n cols Mcur )) (PreH35 : (gauss_inv zp n k M0 Mcur )) (PreH36 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_38 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "fs" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ (((i * cols ) + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * cols ) + k )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_39 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "fs" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ ((i * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * cols )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_40 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) < 0)) (PreH2 : (retval = (-1))) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot < n)) (PreH24 : (0 <= i)) (PreH25 : (i < n)) (PreH26 : (i <> k)) (PreH27 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH28 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH29 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH30 : (mat_mod zp n (n + 1 ) Mcur )) (PreH31 : (gauss_inv zp n k M0 Mcur )) (PreH32 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
  **  ((( &( "fs" ) )) # Int  |->_)
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_41 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH2 : (retval = 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot < n)) (PreH24 : (0 <= i)) (PreH25 : (i < n)) (PreH26 : (i <> k)) (PreH27 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH28 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH29 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH30 : (mat_mod zp n (n + 1 ) Mcur )) (PreH31 : (gauss_inv zp n k M0 Mcur )) (PreH32 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
  **  ((( &( "fs" ) )) # Int  |-> retval)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_42 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z) (retval: Z)  (PreH1 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH2 : (retval = 1)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot < n)) (PreH24 : (0 <= i)) (PreH25 : (i < n)) (PreH26 : (i <> k)) (PreH27 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH28 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH29 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH30 : (mat_mod zp n (n + 1 ) Mcur )) (PreH31 : (gauss_inv zp n k M0 Mcur )) (PreH32 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
  **  ((( &( "fs" ) )) # Int  |-> retval)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_43 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (pv <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (factor <> 0)) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (i <> k)) (PreH28 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH29 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH30 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH31 : (mat_mod zp n (n + 1 ) Mcur )) (PreH32 : (gauss_inv zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
  **  ((( &( "fs" ) )) # Int  |-> retval)
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_44 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (pv <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (factor <> 0)) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (i <> k)) (PreH28 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH29 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH30 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH31 : (mat_mod zp n (n + 1 ) Mcur )) (PreH32 : (gauss_inv zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
  **  ((( &( "fs" ) )) # Int  |-> retval)
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_45 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z) (retval: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)))) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)))) )) (PreH3 : (retval <> 0)) (PreH4 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH5 : (retval = 1)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (pv <> 0)) (PreH11 : (inv <> 0)) (PreH12 : (factor <> 0)) (PreH13 : (cols = (n + 1 ))) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i < n)) (PreH29 : (i <> k)) (PreH30 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH31 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH32 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH33 : (mat_mod zp n (n + 1 ) Mcur )) (PreH34 : (gauss_inv zp n k M0 Mcur )) (PreH35 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_46 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z) (retval: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)))) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)))) )) (PreH3 : (retval <> 0)) (PreH4 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH5 : (retval = 1)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (pv <> 0)) (PreH11 : (inv <> 0)) (PreH12 : (factor <> 0)) (PreH13 : (cols = (n + 1 ))) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i < n)) (PreH29 : (i <> k)) (PreH30 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH31 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH32 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH33 : (mat_mod zp n (n + 1 ) Mcur )) (PreH34 : (gauss_inv zp n k M0 Mcur )) (PreH35 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gauss_solve_mod_gmp_safety_wit_47 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (pv <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (factor <> 0)) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (i <> k)) (PreH28 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH29 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH30 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH31 : (mat_mod zp n (n + 1 ) Mcur )) (PreH32 : (gauss_inv zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_48 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (pv <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (factor <> 0)) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (i <> k)) (PreH28 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH29 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH30 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH31 : (mat_mod zp n (n + 1 ) Mcur )) (PreH32 : (gauss_inv zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gauss_solve_mod_gmp_safety_wit_49 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z)  (PreH1 : (i = k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_50 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (ps_p_v: Z)  (PreH1 : (i = k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gauss_solve_mod_gmp_safety_wit_51 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (ps_p_v: Z) (i_p_v: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
  **  ((( &( "i" ) )) # Int  |-> i_p_v)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_52 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (ps_p_v: Z) (i_p_v: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "pv" ) )) # Ptr  |-> pv)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
  **  ((( &( "ps" ) )) # Int  |-> ps_p_v)
  **  ((( &( "i" ) )) # Int  |-> i_p_v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gauss_solve_mod_gmp_safety_wit_53 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (k_p_v: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (lx)) = n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lx )
  **  ((( &( "k" ) )) # Int  |-> k_p_v)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition gauss_solve_mod_gmp_safety_wit_54 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z)) (k_p_v: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (i >= n)) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + n ))) (PreH27 : (((i * cols ) + n ) <= INT_MAX)) (PreH28 : (rhs_copy_prefix lxcur n i Mfin )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur )
  **  ((( &( "k" ) )) # Int  |-> k_p_v)
|--
  “ False ”
.

Definition gauss_solve_mod_gmp_safety_wit_55 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z)) (k_p_v: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= ((i * cols ) + n ))) (PreH24 : (((i * cols ) + n ) < (n * cols ))) (PreH25 : (INT_MIN <= (i * cols ))) (PreH26 : ((i * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((i * cols ) + n ))) (PreH28 : (((i * cols ) + n ) <= INT_MAX)) (PreH29 : (rhs_copy_prefix lxcur n i Mfin )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur )
  **  ((( &( "k" ) )) # Int  |-> k_p_v)
|--
  “ (((i * cols ) + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * cols ) + n )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_56 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z)) (k_p_v: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= ((i * cols ) + n ))) (PreH24 : (((i * cols ) + n ) < (n * cols ))) (PreH25 : (INT_MIN <= (i * cols ))) (PreH26 : ((i * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((i * cols ) + n ))) (PreH28 : (((i * cols ) + n ) <= INT_MAX)) (PreH29 : (rhs_copy_prefix lxcur n i Mfin )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur )
  **  ((( &( "k" ) )) # Int  |-> k_p_v)
|--
  “ ((i * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * cols )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_57 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z)) (k_p_v: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= ((i * cols ) + n ))) (PreH24 : (((i * cols ) + n ) < (n * cols ))) (PreH25 : (INT_MIN <= (i * cols ))) (PreH26 : ((i * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((i * cols ) + n ))) (PreH28 : (((i * cols ) + n ) <= INT_MAX)) (PreH29 : (rhs_copy_prefix lxcur n i Mfin )),
  (mpz_array x n ((@replace_Znth Z) (i) (((@Znth Z) (((i * cols ) + n )) (lfin) (0))) (lxcur)) )
  **  (mpz_array aug (n * cols ) lfin )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  ((( &( "k" ) )) # Int  |-> k_p_v)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition gauss_solve_mod_gmp_safety_wit_58 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z)) (k_p_v: Z)  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= ((i * cols ) + n ))) (PreH24 : (((i * cols ) + n ) < (n * cols ))) (PreH25 : (INT_MIN <= (i * cols ))) (PreH26 : ((i * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((i * cols ) + n ))) (PreH28 : (((i * cols ) + n ) <= INT_MAX)) (PreH29 : (rhs_copy_prefix lxcur n i Mfin )),
  (mpz_array x n ((@replace_Znth Z) (i) (((@Znth Z) (((i * cols ) + n )) (lfin) (0))) (lxcur)) )
  **  (mpz_array aug (n * cols ) lfin )
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  ((( &( "k" ) )) # Int  |-> k_p_v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gauss_solve_mod_gmp_safety_wit_59 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z)) (k_p_v: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (i >= n)) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + n ))) (PreH27 : (((i * cols ) + n ) <= INT_MAX)) (PreH28 : (rhs_copy_prefix lxcur n i Mfin )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur )
  **  ((( &( "k" ) )) # Int  |-> k_p_v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gauss_solve_mod_gmp_safety_wit_60 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z)) (k_p_v: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= ((i * cols ) + n ))) (PreH24 : (((i * cols ) + n ) < (n * cols ))) (PreH25 : (INT_MIN <= (i * cols ))) (PreH26 : ((i * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((i * cols ) + n ))) (PreH28 : (((i * cols ) + n ) <= INT_MAX)) (PreH29 : (rhs_copy_prefix lxcur n i Mfin )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur )
  **  ((( &( "k" ) )) # Int  |-> k_p_v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gauss_solve_mod_gmp_entail_wit_1 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (((@Zlength Z) (lx)) = n)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array x n lx )
|--
  EX (M: matrix)  (lcur: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (rep_matrix lcur n (n + 1 ) M ) ”
  &&  “ (gauss_inv zp n 0 M0 M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (prime zp )) (PreH9 : (0 <= (n * (n + 1 ) ))) (PreH10 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH11 : (((@Zlength Z) (lx)) = n)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  TT && emp 
|--
  EX (M: matrix) ,
  “ (0 <= 0) ”
  &&  “ (rep_matrix l ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) 0 M0 M ) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_2 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k <= n)) (PreH21 : (rep_matrix lcur n cols M )) (PreH22 : (gauss_inv zp n k M0 M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= k) ”
  &&  “ (k <= n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (0 = 0) ”
  &&  “ ((0 <> 0) -> ((k < n) /\ (((@Znth Z) (((k * cols ) + k )) (lcur) (0)) <> 0))) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (gauss_inv zp n k M0 M ) ”
  &&  “ (pivot_search_zero_prefix n k k M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k <= n)) (PreH21 : (rep_matrix lcur n cols M )) (PreH22 : (gauss_inv zp n k M0 M )),
  TT && emp 
|--
  “ (pivot_search_zero_prefix n k k M ) ”
  &&  “ (((k * (n + 1 ) ) + k ) < (n * (n + 1 ) )) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_2_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k <= n)) (PreH21 : (rep_matrix lcur n cols M )) (PreH22 : (gauss_inv zp n k M0 M )),
  (pivot_search_zero_prefix n k k M )
.

Definition gauss_solve_mod_gmp_entail_wit_2_split_goal_2 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k <= n)) (PreH21 : (rep_matrix lcur n cols M )) (PreH22 : (gauss_inv zp n k M0 M )),
  (((k * (n + 1 ) ) + k ) < (n * (n + 1 ) ))
.

Definition gauss_solve_mod_gmp_entail_wit_3_1 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (ps = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot <= n)) (PreH27 : (0 <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH32 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH33 : (ps = 0)) (PreH34 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (gauss_inv zp n k M0 M )) (PreH37 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  (“ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= n) ”
  &&  “ (0 <= (((pivot + 1 ) * cols ) + k )) ”
  &&  “ ((((pivot + 1 ) * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((pivot + 1 ) * cols )) ”
  &&  “ (((pivot + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((pivot + 1 ) * cols ) + k )) ”
  &&  “ ((((pivot + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (retval = 0) ”
  &&  “ ((retval <> 0) -> (((pivot + 1 ) < n) /\ (((@Znth Z) ((((pivot + 1 ) * cols ) + k )) (lcur) (0)) <> 0))) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (gauss_inv zp n k M0 M ) ”
  &&  “ (pivot_search_zero_prefix n k (pivot + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx ))
  ||
  (“ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= n) ”
  &&  “ ((pivot + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((pivot + 1 ) * cols )) ”
  &&  “ (((pivot + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((pivot + 1 ) * cols ) + k )) ”
  &&  “ ((((pivot + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (retval = 0) ”
  &&  “ ((retval <> 0) -> (((pivot + 1 ) < n) /\ (((@Znth Z) ((((pivot + 1 ) * cols ) + k )) (lcur) (0)) <> 0))) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (gauss_inv zp n k M0 M ) ”
  &&  “ (pivot_search_zero_prefix n k (pivot + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx ))
.

Definition gauss_solve_mod_gmp_entail_wit_3_2 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) < 0)) (PreH3 : (retval = (-1))) (PreH4 : (ps = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot <= n)) (PreH27 : (0 <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH32 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH33 : (ps = 0)) (PreH34 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (gauss_inv zp n k M0 M )) (PreH37 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot <= n) ”
  &&  “ (0 <= ((pivot * cols ) + k )) ”
  &&  “ (((pivot * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + k )) ”
  &&  “ (((pivot * cols ) + k ) <= INT_MAX) ”
  &&  “ (retval = (-1)) ”
  &&  “ ((retval <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0))) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (gauss_inv zp n k M0 M ) ”
  &&  “ (pivot_search_zero_prefix n k pivot M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_entail_wit_3_3 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (ps = 0)) (PreH5 : (pivot < n)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot <= n)) (PreH27 : (0 <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) < (n * cols ))) (PreH29 : (INT_MIN <= (pivot * cols ))) (PreH30 : ((pivot * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH32 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH33 : (ps = 0)) (PreH34 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH35 : (rep_matrix lcur n cols M )) (PreH36 : (gauss_inv zp n k M0 M )) (PreH37 : (pivot_search_zero_prefix n k pivot M )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot <= n) ”
  &&  “ (0 <= ((pivot * cols ) + k )) ”
  &&  “ (((pivot * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + k )) ”
  &&  “ (((pivot * cols ) + k ) <= INT_MAX) ”
  &&  “ (retval = 1) ”
  &&  “ ((retval <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0))) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (gauss_inv zp n k M0 M ) ”
  &&  “ (pivot_search_zero_prefix n k pivot M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_entail_wit_4_1 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot <> k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = 1)) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0) ”
  &&  “ (rep_matrix lcur n (n + 1 ) M ) ”
  &&  “ (gauss_inv zp n k M0 M ) ”
  &&  “ (pivot_search_zero_prefix n k pivot M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot <> k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = 1)) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
).

Definition gauss_solve_mod_gmp_entail_wit_4_1_split_goal_spatial :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot <> k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = 1)) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
.

Definition gauss_solve_mod_gmp_entail_wit_4_2 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot <> k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = (-1))) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0) ”
  &&  “ (rep_matrix lcur n (n + 1 ) M ) ”
  &&  “ (gauss_inv zp n k M0 M ) ”
  &&  “ (pivot_search_zero_prefix n k pivot M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot <> k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = (-1))) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
).

Definition gauss_solve_mod_gmp_entail_wit_4_2_split_goal_spatial :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot <> k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = (-1))) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
.

Definition gauss_solve_mod_gmp_entail_wit_5_1 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_swap (M) (k) (pivot)) )) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (((@Zlength Z) (lx)) = n)) (PreH14 : (rep_matrix l n cols M0 )) (PreH15 : (mat_mod zp n cols M0 )) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (k <= pivot)) (PreH19 : (0 <= pivot)) (PreH20 : (pivot < n)) (PreH21 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)) (PreH22 : (rep_matrix lcur n (n + 1 ) M )) (PreH23 : (gauss_inv zp n k M0 M )) (PreH24 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx )
|--
  EX (M1: matrix)  (l1: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_swap (M) (k) (pivot)) )) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * (n + 1 ) ))) (PreH12 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH13 : (((@Zlength Z) (lx)) = n)) (PreH14 : (rep_matrix l n cols M0 )) (PreH15 : (mat_mod zp n cols M0 )) (PreH16 : (0 <= k)) (PreH17 : (k < n)) (PreH18 : (k <= pivot)) (PreH19 : (0 <= pivot)) (PreH20 : (pivot < n)) (PreH21 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)) (PreH22 : (rep_matrix lcur n (n + 1 ) M )) (PreH23 : (gauss_inv zp n k M0 M )) (PreH24 : (pivot_search_zero_prefix n k pivot M )),
  TT && emp 
|--
  EX (M1: matrix) ,
  “ (0 <= ((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) ”
  &&  “ (((k * (((@Zlength Z) (lx)) + 1 ) ) + k ) < (((@Zlength Z) (lx)) * (((@Zlength Z) (lx)) + 1 ) )) ”
  &&  “ (INT_MIN <= (k * (((@Zlength Z) (lx)) + 1 ) )) ”
  &&  “ ((k * (((@Zlength Z) (lx)) + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) ”
  &&  “ (((k * (((@Zlength Z) (lx)) + 1 ) ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l2 ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M1 ) ”
  &&  “ (mat_mod zp ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M1 ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l2) (0))) ”
  &&  “ (((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l2) (0)) < zp) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_5_2 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = 1)) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  EX (M1: matrix)  (l1: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = 1)) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  TT && emp 
|--
  EX (M1: matrix) ,
  “ (0 <= ((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) ”
  &&  “ (((k * (((@Zlength Z) (lx)) + 1 ) ) + k ) < (((@Zlength Z) (lx)) * (((@Zlength Z) (lx)) + 1 ) )) ”
  &&  “ (INT_MIN <= (k * (((@Zlength Z) (lx)) + 1 ) )) ”
  &&  “ ((k * (((@Zlength Z) (lx)) + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) ”
  &&  “ (((k * (((@Zlength Z) (lx)) + 1 ) ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lcur ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M1 ) ”
  &&  “ (mat_mod zp ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M1 ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur) (0))) ”
  &&  “ (((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur) (0)) < zp) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_5_3 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = (-1))) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  EX (M1: matrix)  (l1: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = k)) (PreH2 : (pivot <> n)) (PreH3 : (ps <> 0)) (PreH4 : (pivot < n)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot <= n)) (PreH26 : (0 <= ((pivot * cols ) + k ))) (PreH27 : (((pivot * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (pivot * cols ))) (PreH29 : ((pivot * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH31 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH32 : (ps = (-1))) (PreH33 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH34 : (rep_matrix lcur n cols M )) (PreH35 : (gauss_inv zp n k M0 M )) (PreH36 : (pivot_search_zero_prefix n k pivot M )),
  TT && emp 
|--
  EX (M1: matrix) ,
  “ (0 <= ((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) ”
  &&  “ (((k * (((@Zlength Z) (lx)) + 1 ) ) + k ) < (((@Zlength Z) (lx)) * (((@Zlength Z) (lx)) + 1 ) )) ”
  &&  “ (INT_MIN <= (k * (((@Zlength Z) (lx)) + 1 ) )) ”
  &&  “ ((k * (((@Zlength Z) (lx)) + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) ”
  &&  “ (((k * (((@Zlength Z) (lx)) + 1 ) ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lcur ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M1 ) ”
  &&  “ (mat_mod zp ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M1 ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur) (0))) ”
  &&  “ (((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur) (0)) < zp) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_6 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (inv: Z)  (PreH1 : (mod_inverse_spec zp ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l1) (0)) inv )) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot < n)) (PreH26 : (0 <= ((k * cols ) + k ))) (PreH27 : (((k * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (k * cols ))) (PreH29 : ((k * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((k * cols ) + k ))) (PreH31 : (((k * cols ) + k ) <= INT_MAX)) (PreH32 : (rep_matrix l1 n cols M1 )) (PreH33 : (mat_mod zp n cols M1 )) (PreH34 : (gauss_inv zp n k M0 M1 )) (PreH35 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH36 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  (store_Z retval_2 inv )
  **  (store_Z retval ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l1) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval_3 0 )
  **  (mpz_array x n lx )
|--
  EX (zinv: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  (store_Z p zp )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_2 zinv )
  **  (store_Z retval_3 0 )
  **  (mpz_array aug (n * (n + 1 ) ) l1 )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (inv: Z)  (PreH1 : (mod_inverse_spec zp ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l1) (0)) inv )) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (aug <> x)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot < n)) (PreH26 : (0 <= ((k * cols ) + k ))) (PreH27 : (((k * cols ) + k ) < (n * cols ))) (PreH28 : (INT_MIN <= (k * cols ))) (PreH29 : ((k * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((k * cols ) + k ))) (PreH31 : (((k * cols ) + k ) <= INT_MAX)) (PreH32 : (rep_matrix l1 n cols M1 )) (PreH33 : (mat_mod zp n cols M1 )) (PreH34 : (gauss_inv zp n k M0 M1 )) (PreH35 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH36 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  (store_Z retval_2 inv )
  **  (store_Z retval ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l1) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval_3 0 )
|--
  EX (zinv: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  (store_Z p zp )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_2 zinv )
  **  (store_Z retval_3 0 )
  **  (mpz_array aug (n * (n + 1 ) ) l1 )
).

Definition gauss_solve_mod_gmp_entail_wit_7 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M1) (k) (zinv)) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M1) (k) (zinv)) )) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot < n)) (PreH24 : (0 <= zinv)) (PreH25 : (zinv < zp)) (PreH26 : (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv )) (PreH27 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH28 : (mat_mod zp n (n + 1 ) M1 )) (PreH29 : (gauss_inv zp n k M0 M1 )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z factor 0 )
  **  (mpz_array x n lx )
|--
  EX (zinv_2: Z)  (M2: matrix)  (l2_2: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= zinv_2) ”
  &&  “ (zinv_2 < zp) ”
  &&  “ (rep_matrix l2_2 n cols M2 ) ”
  &&  “ (mat_mod zp n cols M2 ) ”
  &&  “ (gauss_inv zp n k M0 M2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k 0 M2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv_2 )
  **  (store_Z factor 0 )
  **  (mpz_array aug (n * cols ) l2_2 )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M1) (k) (zinv)) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M1) (k) (zinv)) )) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot < n)) (PreH24 : (0 <= zinv)) (PreH25 : (zinv < zp)) (PreH26 : (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv )) (PreH27 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH28 : (mat_mod zp n (n + 1 ) M1 )) (PreH29 : (gauss_inv zp n k M0 M1 )),
  TT && emp 
|--
  EX (M2: matrix) ,
  “ (rep_matrix l2 ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M2 ) ”
  &&  “ (mat_mod zp ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M2 ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) k M0 M2 ) ”
  &&  “ (pivot_column_prefix_ready zp ((@Zlength Z) (lx)) k 0 M2 ) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_8 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (l2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= zinv)) (PreH26 : (zinv < zp)) (PreH27 : (rep_matrix l2 n cols M2 )) (PreH28 : (mat_mod zp n cols M2 )) (PreH29 : (gauss_inv zp n k M0 M2 )) (PreH30 : (pivot_column_prefix_ready zp n k 0 M2 )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor 0 )
  **  (mpz_array aug (n * cols ) l2 )
  **  (mpz_array x n lx )
|--
  EX (Mcur: matrix)  (lcur2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= ((0 * cols ) + k )) ”
  &&  “ (((0 * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (0 * cols )) ”
  &&  “ ((0 * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((0 * cols ) + k )) ”
  &&  “ (((0 * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lcur2 n cols Mcur ) ”
  &&  “ (mat_mod zp n cols Mcur ) ”
  &&  “ (gauss_inv zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k 0 Mcur ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (zinv: Z) (M2: matrix) (l2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= zinv)) (PreH26 : (zinv < zp)) (PreH27 : (rep_matrix l2 n cols M2 )) (PreH28 : (mat_mod zp n cols M2 )) (PreH29 : (gauss_inv zp n k M0 M2 )) (PreH30 : (pivot_column_prefix_ready zp n k 0 M2 )),
  TT && emp 
|--
  EX (Mcur: matrix) ,
  “ (0 <= 0) ”
  &&  “ (0 <= ((0 * (((@Zlength Z) (lx)) + 1 ) ) + k )) ”
  &&  “ (((0 * (((@Zlength Z) (lx)) + 1 ) ) + k ) < (((@Zlength Z) (lx)) * (((@Zlength Z) (lx)) + 1 ) )) ”
  &&  “ (INT_MIN <= (0 * (((@Zlength Z) (lx)) + 1 ) )) ”
  &&  “ ((0 * (((@Zlength Z) (lx)) + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((0 * (((@Zlength Z) (lx)) + 1 ) ) + k )) ”
  &&  “ (((0 * (((@Zlength Z) (lx)) + 1 ) ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l2 ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) Mcur ) ”
  &&  “ (mat_mod zp ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) Mcur ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp ((@Zlength Z) (lx)) k 0 Mcur ) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_9 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
  (mpz_array aug (n * cols ) lcur2 )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <> k) ”
  &&  “ (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0))) ”
  &&  “ (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp) ”
  &&  “ (rep_matrix lcur2 n (n + 1 ) Mcur ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mcur ) ”
  &&  “ (gauss_inv zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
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

Definition gauss_solve_mod_gmp_entail_wit_9_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
  (mpz_array aug (n * cols ) lcur2 )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  “ (((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0)) < zp) ”
.

Definition gauss_solve_mod_gmp_entail_wit_9_split_goal_2 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
  (mpz_array aug (n * cols ) lcur2 )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
|--
  “ (0 <= ((@Znth Z) (((i * (n + 1 ) ) + k )) (lcur2) (0))) ”
.

Definition gauss_solve_mod_gmp_entail_wit_9_split_goal_spatial :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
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

Definition gauss_solve_mod_gmp_entail_wit_10_1 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (retval: Z) (l2: (@list Z))  (PreH1 : (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)))) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (Mcur) (k) (i) (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)))) )) (PreH3 : (retval <> 0)) (PreH4 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH5 : (retval = 1)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> x)) (PreH10 : (pv <> 0)) (PreH11 : (inv <> 0)) (PreH12 : (factor <> 0)) (PreH13 : (cols = (n + 1 ))) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i < n)) (PreH29 : (i <> k)) (PreH30 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH31 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH32 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH33 : (mat_mod zp n (n + 1 ) Mcur )) (PreH34 : (gauss_inv zp n k M0 Mcur )) (PreH35 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array x n lx )
|--
  (EX (Mnext: matrix)  (lnext: (@list Z))  (zfactor2: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lnext n cols Mnext ) ”
  &&  “ (mat_mod zp n cols Mnext ) ”
  &&  “ (gauss_inv zp n k M0 Mnext ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mnext ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor2 )
  **  (mpz_array aug (n * cols ) lnext )
  **  (mpz_array x n lx ))
  ||
  (EX (Mnext: matrix)  (lnext: (@list Z))  (zfactor2: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lnext n cols Mnext ) ”
  &&  “ (mat_mod zp n cols Mnext ) ”
  &&  “ (gauss_inv zp n k M0 Mnext ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mnext ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor2 )
  **  (mpz_array aug (n * cols ) lnext )
  **  (mpz_array x n lx ))
.

Definition gauss_solve_mod_gmp_entail_wit_10_2 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) = 0)) (PreH3 : (retval = 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (pv <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (factor <> 0)) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (i <> k)) (PreH28 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH29 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH30 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH31 : (mat_mod zp n (n + 1 ) Mcur )) (PreH32 : (gauss_inv zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
|--
  (EX (Mnext: matrix)  (lnext: (@list Z))  (zfactor2: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lnext n cols Mnext ) ”
  &&  “ (mat_mod zp n cols Mnext ) ”
  &&  “ (gauss_inv zp n k M0 Mnext ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mnext ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor2 )
  **  (mpz_array aug (n * cols ) lnext )
  **  (mpz_array x n lx ))
  ||
  (EX (Mnext: matrix)  (lnext: (@list Z))  (zfactor2: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lnext n cols Mnext ) ”
  &&  “ (mat_mod zp n cols Mnext ) ”
  &&  “ (gauss_inv zp n k M0 Mnext ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mnext ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor2 )
  **  (mpz_array aug (n * cols ) lnext )
  **  (mpz_array x n lx ))
.

Definition gauss_solve_mod_gmp_entail_wit_10_3 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i = k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
|--
  (EX (Mnext: matrix)  (lnext: (@list Z))  (zfactor2: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lnext n cols Mnext ) ”
  &&  “ (mat_mod zp n cols Mnext ) ”
  &&  “ (gauss_inv zp n k M0 Mnext ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mnext ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor2 )
  **  (mpz_array aug (n * cols ) lnext )
  **  (mpz_array x n lx ))
  ||
  (EX (Mnext: matrix)  (lnext: (@list Z))  (zfactor2: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + k )) ”
  &&  “ ((((i + 1 ) * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lnext n cols Mnext ) ”
  &&  “ (mat_mod zp n cols Mnext ) ”
  &&  “ (gauss_inv zp n k M0 Mnext ) ”
  &&  “ (pivot_column_prefix_ready zp n k (i + 1 ) Mnext ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor2 )
  **  (mpz_array aug (n * cols ) lnext )
  **  (mpz_array x n lx ))
.

Definition gauss_solve_mod_gmp_entail_wit_11_1 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (Mnext: matrix) (lnext: (@list Z)) (zfactor2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= i)) (PreH26 : (i <= n)) (PreH27 : (i >= n)) (PreH28 : (INT_MIN <= (i * cols ))) (PreH29 : ((i * cols ) <= INT_MAX)) (PreH30 : (INT_MIN <= ((i * cols ) + k ))) (PreH31 : (((i * cols ) + k ) <= INT_MAX)) (PreH32 : (rep_matrix lnext n cols Mnext )) (PreH33 : (mat_mod zp n cols Mnext )) (PreH34 : (gauss_inv zp n k M0 Mnext )) (PreH35 : (pivot_column_prefix_ready zp n k i Mnext )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor2 )
  **  (mpz_array aug (n * cols ) lnext )
  **  (mpz_array x n lx )
|--
  (EX (Mcur_2: matrix)  (lcur2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lcur2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (gauss_inv zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx ))
  ||
  (EX (Mcur_2: matrix)  (lcur2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lcur2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (gauss_inv zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx ))
.

Definition gauss_solve_mod_gmp_entail_wit_11_2 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (Mnext: matrix) (lnext: (@list Z)) (zfactor2: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= i)) (PreH26 : (i <= n)) (PreH27 : (0 <= ((i * cols ) + k ))) (PreH28 : (((i * cols ) + k ) < (n * cols ))) (PreH29 : (INT_MIN <= (i * cols ))) (PreH30 : ((i * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((i * cols ) + k ))) (PreH32 : (((i * cols ) + k ) <= INT_MAX)) (PreH33 : (rep_matrix lnext n cols Mnext )) (PreH34 : (mat_mod zp n cols Mnext )) (PreH35 : (gauss_inv zp n k M0 Mnext )) (PreH36 : (pivot_column_prefix_ready zp n k i Mnext )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor2 )
  **  (mpz_array aug (n * cols ) lnext )
  **  (mpz_array x n lx )
|--
  (EX (Mcur_2: matrix)  (lcur2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i >= n) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lcur2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (gauss_inv zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx ))
  ||
  (EX (Mcur_2: matrix)  (lcur2: (@list Z))  (zfactor: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lcur2 n cols Mcur_2 ) ”
  &&  “ (mat_mod zp n cols Mcur_2 ) ”
  &&  “ (gauss_inv zp n k M0 Mcur_2 ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur_2 ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx ))
.

Definition gauss_solve_mod_gmp_entail_wit_12_1 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot < n)) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (i >= n)) (PreH29 : (INT_MIN <= (i * cols ))) (PreH30 : ((i * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((i * cols ) + k ))) (PreH32 : (((i * cols ) + k ) <= INT_MAX)) (PreH33 : (rep_matrix lcur2 n cols Mcur )) (PreH34 : (mat_mod zp n cols Mcur )) (PreH35 : (gauss_inv zp n k M0 Mcur )) (PreH36 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
|--
  EX (Mdone: matrix)  (ldone: (@list Z))  (zfactor3: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (mat_mod zp n cols Mdone ) ”
  &&  “ (gauss_inv zp n k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp n k Mdone ) ”
  &&  “ (rref_prefix_mod zp n (k + 1 ) Mdone ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor3 )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot < n)) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (i >= n)) (PreH29 : (INT_MIN <= (i * cols ))) (PreH30 : ((i * cols ) <= INT_MAX)) (PreH31 : (INT_MIN <= ((i * cols ) + k ))) (PreH32 : (((i * cols ) + k ) <= INT_MAX)) (PreH33 : (rep_matrix lcur2 n cols Mcur )) (PreH34 : (mat_mod zp n cols Mcur )) (PreH35 : (gauss_inv zp n k M0 Mcur )) (PreH36 : (pivot_column_prefix_ready zp n k i Mcur )),
  TT && emp 
|--
  EX (Mdone: matrix) ,
  “ (rep_matrix lcur2 ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) Mdone ) ”
  &&  “ (mat_mod zp ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) Mdone ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp ((@Zlength Z) (lx)) k Mdone ) ”
  &&  “ (rref_prefix_mod zp ((@Zlength Z) (lx)) (k + 1 ) Mdone ) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_12_2 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot < n)) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ((i * cols ) + k ))) (PreH29 : (((i * cols ) + k ) < (n * cols ))) (PreH30 : (INT_MIN <= (i * cols ))) (PreH31 : ((i * cols ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((i * cols ) + k ))) (PreH33 : (((i * cols ) + k ) <= INT_MAX)) (PreH34 : (rep_matrix lcur2 n cols Mcur )) (PreH35 : (mat_mod zp n cols Mcur )) (PreH36 : (gauss_inv zp n k M0 Mcur )) (PreH37 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
|--
  EX (Mdone: matrix)  (ldone: (@list Z))  (zfactor3: Z) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (mat_mod zp n cols Mdone ) ”
  &&  “ (gauss_inv zp n k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp n k Mdone ) ”
  &&  “ (rref_prefix_mod zp n (k + 1 ) Mdone ) ”
  &&  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor3 )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (pv <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (factor <> 0)) (PreH9 : (cols = (n + 1 ))) (PreH10 : (cols = (n + 1 ))) (PreH11 : (0 <= n)) (PreH12 : (n <= 256)) (PreH13 : (2 <= zp)) (PreH14 : (prime zp )) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((@Zlength Z) (lx)) = n)) (PreH20 : (rep_matrix l n cols M0 )) (PreH21 : (mat_mod zp n cols M0 )) (PreH22 : (0 <= k)) (PreH23 : (k < n)) (PreH24 : (k <= pivot)) (PreH25 : (pivot < n)) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ((i * cols ) + k ))) (PreH29 : (((i * cols ) + k ) < (n * cols ))) (PreH30 : (INT_MIN <= (i * cols ))) (PreH31 : ((i * cols ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((i * cols ) + k ))) (PreH33 : (((i * cols ) + k ) <= INT_MAX)) (PreH34 : (rep_matrix lcur2 n cols Mcur )) (PreH35 : (mat_mod zp n cols Mcur )) (PreH36 : (gauss_inv zp n k M0 Mcur )) (PreH37 : (pivot_column_prefix_ready zp n k i Mcur )),
  TT && emp 
|--
  EX (Mdone: matrix) ,
  “ (rep_matrix lcur2 ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) Mdone ) ”
  &&  “ (mat_mod zp ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) Mdone ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp ((@Zlength Z) (lx)) k Mdone ) ”
  &&  “ (rref_prefix_mod zp ((@Zlength Z) (lx)) (k + 1 ) Mdone ) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_13 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (gauss_inv zp n (k + 1 ) M0 Mdone ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  TT && emp 
|--
  “ (gauss_inv zp n (k + 1 ) M0 Mdone ) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_13_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  (gauss_inv zp n (k + 1 ) M0 Mdone )
.

Definition gauss_solve_mod_gmp_entail_wit_14 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k <= n)) (PreH23 : (0 <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (gauss_inv zp n k M0 Mdone )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
|--
  EX (M_2: matrix)  (lcur: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (rep_matrix lcur n cols M_2 ) ”
  &&  “ (gauss_inv zp n k M0 M_2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k <= n)) (PreH23 : (0 <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (gauss_inv zp n k M0 Mdone )),
  TT && emp 
|--
  EX (M_2: matrix) ,
  “ (rep_matrix ldone ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) M_2 ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) k M0 M_2 ) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_15 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (k: Z) (M: matrix) (lcur: (@list Z))  (PreH1 : (k >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k <= n)) (PreH21 : (rep_matrix lcur n cols M )) (PreH22 : (gauss_inv zp n k M0 M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  EX (Mfin: matrix)  (lfin: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lfin n cols Mfin ) ”
  &&  “ (gauss_inv zp n n M0 Mfin ) ”
  &&  “ (gauss_finished_matrix zp n Mfin ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lx )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (k: Z) (M: matrix) (lcur: (@list Z))  (PreH1 : (k >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k <= n)) (PreH21 : (rep_matrix lcur n cols M )) (PreH22 : (gauss_inv zp n k M0 M )),
  TT && emp 
|--
  EX (Mfin: matrix) ,
  “ (rep_matrix lcur ((@Zlength Z) (lx)) (((@Zlength Z) (lx)) + 1 ) Mfin ) ”
  &&  “ (gauss_inv zp ((@Zlength Z) (lx)) ((@Zlength Z) (lx)) M0 Mfin ) ”
  &&  “ (gauss_finished_matrix zp ((@Zlength Z) (lx)) Mfin ) ”
  &&  emp
).

Definition gauss_solve_mod_gmp_entail_wit_16 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (lx)) = n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lx )
|--
  (EX (lxcur: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lfin n cols Mfin ) ”
  &&  “ (gauss_inv zp n n M0 Mfin ) ”
  &&  “ (gauss_finished_matrix zp n Mfin ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 >= n) ”
  &&  “ (INT_MIN <= (0 * cols )) ”
  &&  “ ((0 * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((0 * cols ) + n )) ”
  &&  “ (((0 * cols ) + n ) <= INT_MAX) ”
  &&  “ (rhs_copy_prefix lxcur n 0 Mfin ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur ))
  ||
  (EX (lxcur: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lfin n cols Mfin ) ”
  &&  “ (gauss_inv zp n n M0 Mfin ) ”
  &&  “ (gauss_finished_matrix zp n Mfin ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= ((0 * cols ) + n )) ”
  &&  “ (((0 * cols ) + n ) < (n * cols )) ”
  &&  “ (INT_MIN <= (0 * cols )) ”
  &&  “ ((0 * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((0 * cols ) + n )) ”
  &&  “ (((0 * cols ) + n ) <= INT_MAX) ”
  &&  “ (rhs_copy_prefix lxcur n 0 Mfin ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur ))
.

Definition gauss_solve_mod_gmp_entail_wit_17 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= ((i * cols ) + n ))) (PreH24 : (((i * cols ) + n ) < (n * cols ))) (PreH25 : (INT_MIN <= (i * cols ))) (PreH26 : ((i * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((i * cols ) + n ))) (PreH28 : (((i * cols ) + n ) <= INT_MAX)) (PreH29 : (rhs_copy_prefix lxcur n i Mfin )),
  (mpz_array x n ((@replace_Znth Z) (i) (((@Znth Z) (((i * cols ) + n )) (lfin) (0))) (lxcur)) )
  **  (mpz_array aug (n * cols ) lfin )
  **  (store_Z p zp )
|--
  (EX (lxcur_2: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lfin n cols Mfin ) ”
  &&  “ (gauss_inv zp n n M0 Mfin ) ”
  &&  “ (gauss_finished_matrix zp n Mfin ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + n )) ”
  &&  “ ((((i + 1 ) * cols ) + n ) <= INT_MAX) ”
  &&  “ (rhs_copy_prefix lxcur_2 n (i + 1 ) Mfin ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur_2 ))
  ||
  (EX (lxcur_2: (@list Z)) ,
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lfin n cols Mfin ) ”
  &&  “ (gauss_inv zp n n M0 Mfin ) ”
  &&  “ (gauss_finished_matrix zp n Mfin ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * cols ) + n )) ”
  &&  “ ((((i + 1 ) * cols ) + n ) < (n * cols )) ”
  &&  “ (INT_MIN <= ((i + 1 ) * cols )) ”
  &&  “ (((i + 1 ) * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (((i + 1 ) * cols ) + n )) ”
  &&  “ ((((i + 1 ) * cols ) + n ) <= INT_MAX) ”
  &&  “ (rhs_copy_prefix lxcur_2 n (i + 1 ) Mfin ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur_2 ))
.

Definition gauss_solve_mod_gmp_return_wit_1 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (i >= n)) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + n ))) (PreH27 : (((i * cols ) + n ) <= INT_MAX)) (PreH28 : (rhs_copy_prefix lxcur n i Mfin )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur )
|--
  EX (M2: matrix)  (l2: (@list Z))  (lx2: (@list Z))  (X: vector) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (1 = 1) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (i >= n)) (PreH24 : (INT_MIN <= (i * cols ))) (PreH25 : ((i * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((i * cols ) + n ))) (PreH27 : (((i * cols ) + n ) <= INT_MAX)) (PreH28 : (rhs_copy_prefix lxcur n i Mfin )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
|--
  EX (M2: matrix)  (l2: (@list Z))  (X: vector) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rep_vector lxcur n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition gauss_solve_mod_gmp_return_wit_2 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= ((i * cols ) + n ))) (PreH24 : (((i * cols ) + n ) < (n * cols ))) (PreH25 : (INT_MIN <= (i * cols ))) (PreH26 : ((i * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((i * cols ) + n ))) (PreH28 : (((i * cols ) + n ) <= INT_MAX)) (PreH29 : (rhs_copy_prefix lxcur n i Mfin )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur )
|--
  EX (M2: matrix)  (l2: (@list Z))  (lx2: (@list Z))  (X: vector) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (1 = 1) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= ((i * cols ) + n ))) (PreH24 : (((i * cols ) + n ) < (n * cols ))) (PreH25 : (INT_MIN <= (i * cols ))) (PreH26 : ((i * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((i * cols ) + n ))) (PreH28 : (((i * cols ) + n ) <= INT_MAX)) (PreH29 : (rhs_copy_prefix lxcur n i Mfin )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
|--
  EX (M2: matrix)  (l2: (@list Z))  (X: vector) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rep_vector lxcur n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition gauss_solve_mod_gmp_return_wit_3 :=
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = n)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (pivot >= n)) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH29 : (ps = 0)) (PreH30 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (gauss_inv zp n k M0 M )) (PreH33 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  EX (M2: matrix)  (l2: (@list Z))  (lx2: (@list Z))  (X: vector) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (0 = 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
) \/
(
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (pivot = n)) (PreH2 : (pivot >= n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (pivot >= n)) (PreH25 : (INT_MIN <= (pivot * cols ))) (PreH26 : ((pivot * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH28 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH29 : (ps = 0)) (PreH30 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH31 : (rep_matrix lcur n cols M )) (PreH32 : (gauss_inv zp n k M0 M )) (PreH33 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (M2: matrix)  (l2: (@list Z))  (X: vector) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition gauss_solve_mod_gmp_partial_solve_wit_1 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (ps: Z)  (PreH1 : (ps = 0)) (PreH2 : (pivot < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot <= n)) (PreH24 : (0 <= ((pivot * cols ) + k ))) (PreH25 : (((pivot * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (pivot * cols ))) (PreH27 : ((pivot * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((pivot * cols ) + k ))) (PreH29 : (((pivot * cols ) + k ) <= INT_MAX)) (PreH30 : (ps = 0)) (PreH31 : ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)))) (PreH32 : (rep_matrix lcur n cols M )) (PreH33 : (gauss_inv zp n k M0 M )) (PreH34 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lcur )
  **  (mpz_array x n lx )
|--
  “ (ps = 0) ”
  &&  “ (pivot < n) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot <= n) ”
  &&  “ (0 <= ((pivot * cols ) + k )) ”
  &&  “ (((pivot * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (pivot * cols )) ”
  &&  “ ((pivot * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((pivot * cols ) + k )) ”
  &&  “ (((pivot * cols ) + k ) <= INT_MAX) ”
  &&  “ (ps = 0) ”
  &&  “ ((ps <> 0) -> ((pivot < n) /\ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0))) ”
  &&  “ (rep_matrix lcur n cols M ) ”
  &&  “ (gauss_inv zp n k M0 M ) ”
  &&  “ (pivot_search_zero_prefix n k pivot M ) ”
  &&  (store_Z (aug + (((pivot * cols ) + k ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) )
  **  (mpz_missing_i aug ((pivot * cols ) + k ) 0 (n * cols ) lcur )
  **  (store_Z p zp )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_2 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (lcur: (@list Z)) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (((@Zlength Z) (lx)) = n)) (PreH13 : (rep_matrix l n cols M0 )) (PreH14 : (mat_mod zp n cols M0 )) (PreH15 : (0 <= k)) (PreH16 : (k < n)) (PreH17 : (k <= pivot)) (PreH18 : (0 <= pivot)) (PreH19 : (pivot < n)) (PreH20 : (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0)) (PreH21 : (rep_matrix lcur n (n + 1 ) M )) (PreH22 : (gauss_inv zp n k M0 M )) (PreH23 : (pivot_search_zero_prefix n k pivot M )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
  **  (mpz_array x n lx )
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
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (((@Znth Z) (((pivot * cols ) + k )) (lcur) (0)) <> 0) ”
  &&  “ (rep_matrix lcur n (n + 1 ) M ) ”
  &&  “ (gauss_inv zp n k M0 M ) ”
  &&  “ (pivot_search_zero_prefix n k pivot M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_3 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (cols = (n + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n <= 256)) (PreH9 : (2 <= zp)) (PreH10 : (prime zp )) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (lx)) = n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (k <= pivot)) (PreH21 : (pivot < n)) (PreH22 : (0 <= ((k * cols ) + k ))) (PreH23 : (((k * cols ) + k ) < (n * cols ))) (PreH24 : (INT_MIN <= (k * cols ))) (PreH25 : ((k * cols ) <= INT_MAX)) (PreH26 : (INT_MIN <= ((k * cols ) + k ))) (PreH27 : (((k * cols ) + k ) <= INT_MAX)) (PreH28 : (rep_matrix l1 n cols M1 )) (PreH29 : (mat_mod zp n cols M1 )) (PreH30 : (gauss_inv zp n k M0 M1 )) (PreH31 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH32 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_4 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot < n)) (PreH23 : (0 <= ((k * cols ) + k ))) (PreH24 : (((k * cols ) + k ) < (n * cols ))) (PreH25 : (INT_MIN <= (k * cols ))) (PreH26 : ((k * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((k * cols ) + k ))) (PreH28 : (((k * cols ) + k ) <= INT_MAX)) (PreH29 : (rep_matrix l1 n cols M1 )) (PreH30 : (mat_mod zp n cols M1 )) (PreH31 : (gauss_inv zp n k M0 M1 )) (PreH32 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH33 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_5 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((@Zlength Z) (lx)) = n)) (PreH17 : (rep_matrix l n cols M0 )) (PreH18 : (mat_mod zp n cols M0 )) (PreH19 : (0 <= k)) (PreH20 : (k < n)) (PreH21 : (k <= pivot)) (PreH22 : (pivot < n)) (PreH23 : (0 <= ((k * cols ) + k ))) (PreH24 : (((k * cols ) + k ) < (n * cols ))) (PreH25 : (INT_MIN <= (k * cols ))) (PreH26 : ((k * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((k * cols ) + k ))) (PreH28 : (((k * cols ) + k ) <= INT_MAX)) (PreH29 : (rep_matrix l1 n cols M1 )) (PreH30 : (mat_mod zp n cols M1 )) (PreH31 : (gauss_inv zp n k M0 M1 )) (PreH32 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH33 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_6 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot < n)) (PreH24 : (0 <= ((k * cols ) + k ))) (PreH25 : (((k * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (k * cols ))) (PreH27 : ((k * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((k * cols ) + k ))) (PreH29 : (((k * cols ) + k ) <= INT_MAX)) (PreH30 : (rep_matrix l1 n cols M1 )) (PreH31 : (mat_mod zp n cols M1 )) (PreH32 : (gauss_inv zp n k M0 M1 )) (PreH33 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH34 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_2)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_7 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= (n * (n + 1 ) ))) (PreH16 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH17 : (((@Zlength Z) (lx)) = n)) (PreH18 : (rep_matrix l n cols M0 )) (PreH19 : (mat_mod zp n cols M0 )) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (k <= pivot)) (PreH23 : (pivot < n)) (PreH24 : (0 <= ((k * cols ) + k ))) (PreH25 : (((k * cols ) + k ) < (n * cols ))) (PreH26 : (INT_MIN <= (k * cols ))) (PreH27 : ((k * cols ) <= INT_MAX)) (PreH28 : (INT_MIN <= ((k * cols ) + k ))) (PreH29 : (((k * cols ) + k ) <= INT_MAX)) (PreH30 : (rep_matrix l1 n cols M1 )) (PreH31 : (mat_mod zp n cols M1 )) (PreH32 : (gauss_inv zp n k M0 M1 )) (PreH33 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH34 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_8 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= ((k * cols ) + k ))) (PreH26 : (((k * cols ) + k ) < (n * cols ))) (PreH27 : (INT_MIN <= (k * cols ))) (PreH28 : ((k * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((k * cols ) + k ))) (PreH30 : (((k * cols ) + k ) <= INT_MAX)) (PreH31 : (rep_matrix l1 n cols M1 )) (PreH32 : (mat_mod zp n cols M1 )) (PreH33 : (gauss_inv zp n k M0 M1 )) (PreH34 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH35 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval_3)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_9 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= ((k * cols ) + k ))) (PreH26 : (((k * cols ) + k ) < (n * cols ))) (PreH27 : (INT_MIN <= (k * cols ))) (PreH28 : ((k * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((k * cols ) + k ))) (PreH30 : (((k * cols ) + k ) <= INT_MAX)) (PreH31 : (rep_matrix l1 n cols M1 )) (PreH32 : (mat_mod zp n cols M1 )) (PreH33 : (gauss_inv zp n k M0 M1 )) (PreH34 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH35 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (mpz_array x n lx )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  (store_Z retval 0 )
  **  (store_Z (aug + (((k * cols ) + k ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_missing_i aug ((k * cols ) + k ) 0 (n * cols ) l1 )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z p zp )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_10 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (cols: Z) (k: Z) (pivot: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= ((k * cols ) + k ))) (PreH26 : (((k * cols ) + k ) < (n * cols ))) (PreH27 : (INT_MIN <= (k * cols ))) (PreH28 : ((k * cols ) <= INT_MAX)) (PreH29 : (INT_MIN <= ((k * cols ) + k ))) (PreH30 : (((k * cols ) + k ) <= INT_MAX)) (PreH31 : (rep_matrix l1 n cols M1 )) (PreH32 : (mat_mod zp n cols M1 )) (PreH33 : (gauss_inv zp n k M0 M1 )) (PreH34 : (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0)))) (PreH35 : (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp)),
  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z retval_3 0 )
  **  (store_Z retval_2 0 )
  **  (store_Z p zp )
  **  (mpz_array x n lx )
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l1) (0)) < zp) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (k * cols )) ”
  &&  “ ((k * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((k * cols ) + k )) ”
  &&  “ (((k * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix l1 n cols M1 ) ”
  &&  “ (mat_mod zp n cols M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  “ (0 < ((@Znth Z) (((k * cols ) + k )) (l1) (0))) ”
  &&  “ (((@Znth Z) (((k * cols ) + k )) (l1) (0)) < zp) ”
  &&  (store_Z retval_2 0 )
  **  (store_Z retval ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l1) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) l1 )
  **  (store_Z retval_3 0 )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_11 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (lx)) = n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (k <= pivot)) (PreH21 : (pivot < n)) (PreH22 : (0 <= zinv)) (PreH23 : (zinv < zp)) (PreH24 : (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv )) (PreH25 : (rep_matrix l1 n (n + 1 ) M1 )) (PreH26 : (mat_mod zp n (n + 1 ) M1 )) (PreH27 : (gauss_inv zp n k M0 M1 )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor 0 )
  **  (mpz_array aug (n * (n + 1 ) ) l1 )
  **  (mpz_array x n lx )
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
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (mod_inverse_spec zp ((@Znth Z) (((k * cols ) + k )) (l1) (0)) zinv ) ”
  &&  “ (rep_matrix l1 n (n + 1 ) M1 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M1 ) ”
  &&  “ (gauss_inv zp n k M0 M1 ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l1 )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z factor 0 )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_12 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (zfactor: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (i <> k)) (PreH2 : (i < n)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (aug <> x)) (PreH7 : (pv <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (factor <> 0)) (PreH10 : (cols = (n + 1 ))) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * cols ))) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (rep_matrix l n cols M0 )) (PreH22 : (mat_mod zp n cols M0 )) (PreH23 : (0 <= k)) (PreH24 : (k < n)) (PreH25 : (k <= pivot)) (PreH26 : (pivot < n)) (PreH27 : (0 <= i)) (PreH28 : (i <= n)) (PreH29 : (0 <= ((i * cols ) + k ))) (PreH30 : (((i * cols ) + k ) < (n * cols ))) (PreH31 : (INT_MIN <= (i * cols ))) (PreH32 : ((i * cols ) <= INT_MAX)) (PreH33 : (INT_MIN <= ((i * cols ) + k ))) (PreH34 : (((i * cols ) + k ) <= INT_MAX)) (PreH35 : (rep_matrix lcur2 n cols Mcur )) (PreH36 : (mat_mod zp n cols Mcur )) (PreH37 : (gauss_inv zp n k M0 Mcur )) (PreH38 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * cols ) lcur2 )
  **  (mpz_array x n lx )
|--
  “ (i <> k) ”
  &&  “ (i < n) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + k )) ”
  &&  “ (((i * cols ) + k ) <= INT_MAX) ”
  &&  “ (rep_matrix lcur2 n cols Mcur ) ”
  &&  “ (mat_mod zp n cols Mcur ) ”
  &&  “ (gauss_inv zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur ) ”
  &&  (store_Z factor zfactor )
  **  (store_Z (aug + (((i * cols ) + k ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (mpz_missing_i aug ((i * cols ) + k ) 0 (n * cols ) lcur2 )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_13 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (prime zp )) (PreH13 : (0 <= (n * (n + 1 ) ))) (PreH14 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH15 : (((@Zlength Z) (lx)) = n)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (0 <= k)) (PreH19 : (k < n)) (PreH20 : (k <= pivot)) (PreH21 : (pivot < n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (i <> k)) (PreH25 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH26 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH27 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH28 : (mat_mod zp n (n + 1 ) Mcur )) (PreH29 : (gauss_inv zp n k M0 Mcur )) (PreH30 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <> k) ”
  &&  “ (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0))) ”
  &&  “ (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp) ”
  &&  “ (rep_matrix lcur2 n (n + 1 ) Mcur ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mcur ) ”
  &&  “ (gauss_inv zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur ) ”
  &&  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_14 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mcur: matrix) (lcur2: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) > 0)) (PreH3 : (retval = 1)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> x)) (PreH8 : (pv <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (factor <> 0)) (PreH11 : (cols = (n + 1 ))) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (0 <= i)) (PreH26 : (i < n)) (PreH27 : (i <> k)) (PreH28 : (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0)))) (PreH29 : (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp)) (PreH30 : (rep_matrix lcur2 n (n + 1 ) Mcur )) (PreH31 : (mat_mod zp n (n + 1 ) Mcur )) (PreH32 : (gauss_inv zp n k M0 Mcur )) (PreH33 : (pivot_column_prefix_ready zp n k i Mcur )),
  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (mpz_array x n lx )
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
  &&  “ (0 <= ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0))) ”
  &&  “ (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) < zp) ”
  &&  “ (rep_matrix lcur2 n (n + 1 ) Mcur ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mcur ) ”
  &&  “ (retval <> 0) ”
  &&  “ (((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) > 0) ”
  &&  “ (retval = 1) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
  &&  “ (pv <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <> k) ”
  &&  “ (0 <= ((@Znth Z) (((i * cols ) + k )) (lcur2) (0))) ”
  &&  “ (((@Znth Z) (((i * cols ) + k )) (lcur2) (0)) < zp) ”
  &&  “ (rep_matrix lcur2 n (n + 1 ) Mcur ) ”
  &&  “ (mat_mod zp n (n + 1 ) Mcur ) ”
  &&  “ (gauss_inv zp n k M0 Mcur ) ”
  &&  “ (pivot_column_prefix_ready zp n k i Mcur ) ”
  &&  (store_Z p zp )
  **  (store_Z factor ((@Znth Z) (((i * (((@Zlength Z) (lx)) + 1 ) ) + k )) (lcur2) (0)) )
  **  (mpz_array aug (n * (n + 1 ) ) lcur2 )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_15 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (zfactor3: Z) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (store_Z factor zfactor3 )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (mat_mod zp n cols Mdone ) ”
  &&  “ (gauss_inv zp n k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp n k Mdone ) ”
  &&  “ (rref_prefix_mod zp n (k + 1 ) Mdone ) ”
  &&  (store_Z factor zfactor3 )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_16 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (mat_mod zp n cols Mdone ) ”
  &&  “ (gauss_inv zp n k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp n k Mdone ) ”
  &&  “ (rref_prefix_mod zp n (k + 1 ) Mdone ) ”
  &&  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((factor)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_17 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (zinv: Z) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (mat_mod zp n cols Mdone ) ”
  &&  “ (gauss_inv zp n k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp n k Mdone ) ”
  &&  “ (rref_prefix_mod zp n (k + 1 ) Mdone ) ”
  &&  (store_Z inv zinv )
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_18 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (mat_mod zp n cols Mdone ) ”
  &&  “ (gauss_inv zp n k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp n k Mdone ) ”
  &&  “ (rref_prefix_mod zp n (k + 1 ) Mdone ) ”
  &&  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((inv)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_19 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (l1: (@list Z)) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  (store_Z p zp )
  **  (store_Z pv ((@Znth Z) (((k * cols ) + k )) (l1) (0)) )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (mat_mod zp n cols Mdone ) ”
  &&  “ (gauss_inv zp n k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp n k Mdone ) ”
  &&  “ (rref_prefix_mod zp n (k + 1 ) Mdone ) ”
  &&  (store_Z pv ((@Znth Z) (((k * (((@Zlength Z) (lx)) + 1 ) ) + k )) (l1) (0)) )
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_20 :=
forall (M0: matrix) (l: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (M: matrix) (M1: matrix) (M2: matrix) (Mdone: matrix) (ldone: (@list Z)) (pv: Z) (inv: Z) (factor: Z) (cols: Z) (k: Z) (pivot: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (aug <> 0)) (PreH2 : (x <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> x)) (PreH5 : (pv <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (factor <> 0)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((@Zlength Z) (lx)) = n)) (PreH19 : (rep_matrix l n cols M0 )) (PreH20 : (mat_mod zp n cols M0 )) (PreH21 : (0 <= k)) (PreH22 : (k < n)) (PreH23 : (k <= pivot)) (PreH24 : (pivot < n)) (PreH25 : (rep_matrix ldone n cols Mdone )) (PreH26 : (mat_mod zp n cols Mdone )) (PreH27 : (gauss_inv zp n k M0 Mdone )) (PreH28 : (pivot_column_ready zp n k Mdone )) (PreH29 : (rref_prefix_mod zp n (k + 1 ) Mdone )),
  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (k <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (rep_matrix ldone n cols Mdone ) ”
  &&  “ (mat_mod zp n cols Mdone ) ”
  &&  “ (gauss_inv zp n k M0 Mdone ) ”
  &&  “ (pivot_column_ready zp n k Mdone ) ”
  &&  “ (rref_prefix_mod zp n (k + 1 ) Mdone ) ”
  &&  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((pv)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (mpz_array aug (n * cols ) ldone )
  **  (mpz_array x n lx )
.

Definition gauss_solve_mod_gmp_partial_solve_wit_21 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (Mfin: matrix) (lfin: (@list Z)) (cols: Z) (i: Z) (lxcur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (aug <> 0)) (PreH3 : (x <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> x)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (rep_matrix l n cols M0 )) (PreH17 : (mat_mod zp n cols M0 )) (PreH18 : (rep_matrix lfin n cols Mfin )) (PreH19 : (gauss_inv zp n n M0 Mfin )) (PreH20 : (gauss_finished_matrix zp n Mfin )) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= ((i * cols ) + n ))) (PreH24 : (((i * cols ) + n ) < (n * cols ))) (PreH25 : (INT_MIN <= (i * cols ))) (PreH26 : ((i * cols ) <= INT_MAX)) (PreH27 : (INT_MIN <= ((i * cols ) + n ))) (PreH28 : (((i * cols ) + n ) <= INT_MAX)) (PreH29 : (rhs_copy_prefix lxcur n i Mfin )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) lfin )
  **  (mpz_array x n lxcur )
|--
  “ (i < n) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> x) ”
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
  &&  “ (rep_matrix l n cols M0 ) ”
  &&  “ (mat_mod zp n cols M0 ) ”
  &&  “ (rep_matrix lfin n cols Mfin ) ”
  &&  “ (gauss_inv zp n n M0 Mfin ) ”
  &&  “ (gauss_finished_matrix zp n Mfin ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) < (n * cols )) ”
  &&  “ (INT_MIN <= (i * cols )) ”
  &&  “ ((i * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) <= INT_MAX) ”
  &&  “ (rhs_copy_prefix lxcur n i Mfin ) ”
  &&  (store_Z (x + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (lxcur) (0)) )
  **  (store_Z (aug + (((i * cols ) + n ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * cols ) + n )) (lfin) (0)) )
  **  (mpz_missing_i x i 0 n lxcur )
  **  (mpz_missing_i aug ((i * cols ) + n ) 0 (n * cols ) lfin )
  **  (store_Z p zp )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_gauss_solve_mod_gmp_safety_wit_1 : gauss_solve_mod_gmp_safety_wit_1.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_2 : gauss_solve_mod_gmp_safety_wit_2.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_3 : gauss_solve_mod_gmp_safety_wit_3.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_4 : gauss_solve_mod_gmp_safety_wit_4.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_5 : gauss_solve_mod_gmp_safety_wit_5.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_6 : gauss_solve_mod_gmp_safety_wit_6.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_7 : gauss_solve_mod_gmp_safety_wit_7.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_8 : gauss_solve_mod_gmp_safety_wit_8.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_9 : gauss_solve_mod_gmp_safety_wit_9.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_10 : gauss_solve_mod_gmp_safety_wit_10.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_11 : gauss_solve_mod_gmp_safety_wit_11.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_12 : gauss_solve_mod_gmp_safety_wit_12.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_13 : gauss_solve_mod_gmp_safety_wit_13.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_14 : gauss_solve_mod_gmp_safety_wit_14.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_15 : gauss_solve_mod_gmp_safety_wit_15.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_16 : gauss_solve_mod_gmp_safety_wit_16.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_17 : gauss_solve_mod_gmp_safety_wit_17.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_18 : gauss_solve_mod_gmp_safety_wit_18.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_19 : gauss_solve_mod_gmp_safety_wit_19.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_20 : gauss_solve_mod_gmp_safety_wit_20.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_21 : gauss_solve_mod_gmp_safety_wit_21.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_22 : gauss_solve_mod_gmp_safety_wit_22.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_23 : gauss_solve_mod_gmp_safety_wit_23.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_24 : gauss_solve_mod_gmp_safety_wit_24.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_25 : gauss_solve_mod_gmp_safety_wit_25.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_26 : gauss_solve_mod_gmp_safety_wit_26.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_27 : gauss_solve_mod_gmp_safety_wit_27.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_28 : gauss_solve_mod_gmp_safety_wit_28.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_29 : gauss_solve_mod_gmp_safety_wit_29.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_30 : gauss_solve_mod_gmp_safety_wit_30.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_31 : gauss_solve_mod_gmp_safety_wit_31.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_32 : gauss_solve_mod_gmp_safety_wit_32.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_33 : gauss_solve_mod_gmp_safety_wit_33.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_34 : gauss_solve_mod_gmp_safety_wit_34.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_35 : gauss_solve_mod_gmp_safety_wit_35.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_36 : gauss_solve_mod_gmp_safety_wit_36.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_37 : gauss_solve_mod_gmp_safety_wit_37.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_38 : gauss_solve_mod_gmp_safety_wit_38.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_39 : gauss_solve_mod_gmp_safety_wit_39.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_40 : gauss_solve_mod_gmp_safety_wit_40.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_41 : gauss_solve_mod_gmp_safety_wit_41.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_42 : gauss_solve_mod_gmp_safety_wit_42.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_43 : gauss_solve_mod_gmp_safety_wit_43.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_44 : gauss_solve_mod_gmp_safety_wit_44.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_45 : gauss_solve_mod_gmp_safety_wit_45.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_46 : gauss_solve_mod_gmp_safety_wit_46.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_47 : gauss_solve_mod_gmp_safety_wit_47.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_48 : gauss_solve_mod_gmp_safety_wit_48.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_49 : gauss_solve_mod_gmp_safety_wit_49.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_50 : gauss_solve_mod_gmp_safety_wit_50.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_51 : gauss_solve_mod_gmp_safety_wit_51.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_52 : gauss_solve_mod_gmp_safety_wit_52.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_53 : gauss_solve_mod_gmp_safety_wit_53.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_54 : gauss_solve_mod_gmp_safety_wit_54.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_55 : gauss_solve_mod_gmp_safety_wit_55.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_56 : gauss_solve_mod_gmp_safety_wit_56.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_57 : gauss_solve_mod_gmp_safety_wit_57.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_58 : gauss_solve_mod_gmp_safety_wit_58.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_59 : gauss_solve_mod_gmp_safety_wit_59.
Axiom proof_of_gauss_solve_mod_gmp_safety_wit_60 : gauss_solve_mod_gmp_safety_wit_60.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_1 : gauss_solve_mod_gmp_entail_wit_1.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_2 : gauss_solve_mod_gmp_entail_wit_2.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_3_1 : gauss_solve_mod_gmp_entail_wit_3_1.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_3_2 : gauss_solve_mod_gmp_entail_wit_3_2.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_3_3 : gauss_solve_mod_gmp_entail_wit_3_3.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_4_1 : gauss_solve_mod_gmp_entail_wit_4_1.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_4_2 : gauss_solve_mod_gmp_entail_wit_4_2.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_5_1 : gauss_solve_mod_gmp_entail_wit_5_1.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_5_2 : gauss_solve_mod_gmp_entail_wit_5_2.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_5_3 : gauss_solve_mod_gmp_entail_wit_5_3.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_6 : gauss_solve_mod_gmp_entail_wit_6.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_7 : gauss_solve_mod_gmp_entail_wit_7.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_8 : gauss_solve_mod_gmp_entail_wit_8.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_9 : gauss_solve_mod_gmp_entail_wit_9.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_10_1 : gauss_solve_mod_gmp_entail_wit_10_1.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_10_2 : gauss_solve_mod_gmp_entail_wit_10_2.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_10_3 : gauss_solve_mod_gmp_entail_wit_10_3.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_11_1 : gauss_solve_mod_gmp_entail_wit_11_1.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_11_2 : gauss_solve_mod_gmp_entail_wit_11_2.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_12_1 : gauss_solve_mod_gmp_entail_wit_12_1.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_12_2 : gauss_solve_mod_gmp_entail_wit_12_2.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_13 : gauss_solve_mod_gmp_entail_wit_13.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_14 : gauss_solve_mod_gmp_entail_wit_14.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_15 : gauss_solve_mod_gmp_entail_wit_15.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_16 : gauss_solve_mod_gmp_entail_wit_16.
Axiom proof_of_gauss_solve_mod_gmp_entail_wit_17 : gauss_solve_mod_gmp_entail_wit_17.
Axiom proof_of_gauss_solve_mod_gmp_return_wit_1 : gauss_solve_mod_gmp_return_wit_1.
Axiom proof_of_gauss_solve_mod_gmp_return_wit_2 : gauss_solve_mod_gmp_return_wit_2.
Axiom proof_of_gauss_solve_mod_gmp_return_wit_3 : gauss_solve_mod_gmp_return_wit_3.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_1 : gauss_solve_mod_gmp_partial_solve_wit_1.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_2 : gauss_solve_mod_gmp_partial_solve_wit_2.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_3 : gauss_solve_mod_gmp_partial_solve_wit_3.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_4 : gauss_solve_mod_gmp_partial_solve_wit_4.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_5 : gauss_solve_mod_gmp_partial_solve_wit_5.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_6 : gauss_solve_mod_gmp_partial_solve_wit_6.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_7 : gauss_solve_mod_gmp_partial_solve_wit_7.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_8 : gauss_solve_mod_gmp_partial_solve_wit_8.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_9 : gauss_solve_mod_gmp_partial_solve_wit_9.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_10 : gauss_solve_mod_gmp_partial_solve_wit_10.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_11 : gauss_solve_mod_gmp_partial_solve_wit_11.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_12 : gauss_solve_mod_gmp_partial_solve_wit_12.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_13 : gauss_solve_mod_gmp_partial_solve_wit_13.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_14 : gauss_solve_mod_gmp_partial_solve_wit_14.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_15 : gauss_solve_mod_gmp_partial_solve_wit_15.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_16 : gauss_solve_mod_gmp_partial_solve_wit_16.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_17 : gauss_solve_mod_gmp_partial_solve_wit_17.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_18 : gauss_solve_mod_gmp_partial_solve_wit_18.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_19 : gauss_solve_mod_gmp_partial_solve_wit_19.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_20 : gauss_solve_mod_gmp_partial_solve_wit_20.
Axiom proof_of_gauss_solve_mod_gmp_partial_solve_wit_21 : gauss_solve_mod_gmp_partial_solve_wit_21.

End VC_Correct.
