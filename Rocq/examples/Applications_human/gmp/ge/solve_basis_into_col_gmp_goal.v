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
Module solve_basis_into_col_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (A: matrix),
ALL (B: matrix),
ALL (la: (@list Z)),
ALL (linv: (@list Z)),
ALL (laug: (@list Z)),
ALL (lx: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as col), ((_ as inv), ((_ as aug), (_ as x))))))) =>
  (“ (a <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> inv) ”
  &&  “ (a <> aug) ”
  &&  “ (a <> x) ”
  &&  “ (inv <> aug) ”
  &&  “ (inv <> x) ”
  &&  “ (aug <> x) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv n col B ) ”
  &&  “ (inverse_cols_prefix_spec zp n A B col ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )))
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as col), ((_ as inv), ((_ as aug), (_ as x))))))) retval =>
(orp
  (EX (linv2: (@list Z))  (laug2: (@list Z))  (lx2: (@list Z)) ,
  “ (retval = 0) ”
  &&  “ (partial_rep_matrix_cols linv2 n col B ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 ))
  (EX (linv2_2: (@list Z))  (laug2_2: (@list Z))  (lx2_2: (@list Z))  (Inv2: matrix) ,
  “ (retval = 1) ”
  &&  “ (partial_rep_matrix_cols linv2_2 n (col + 1 ) Inv2 ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2_2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2_2 )
  **  (mpz_array x n lx2_2 ))))
  F.
End solve_basis_into_col_gmp.
Module copy_vector_to_col_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (B: matrix),
ALL (X: vector),
ALL (linv: (@list Z)),
ALL (lx: (@list Z)),
HoareFun ([i32;  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as x), ((_ as col), (_ as inv)))) =>
  (“ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_vector lx n X ) ”
  &&  “ (partial_rep_matrix_cols linv n col B ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv )))
  (fun '((_ as n), ((_ as x), ((_ as col), (_ as inv)))) (_ : unit) =>
  (EX (linv2: (@list Z)) ,
  “ (partial_rep_matrix_cols linv2 n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv2 )))
  F.
End copy_vector_to_col_gmp.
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
Module build_aug_basis_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (A: matrix),
ALL (la: (@list Z)),
ALL (laug: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as col), (_ as aug))))) =>
  (“ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug )))
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as col), (_ as aug))))) (_ : unit) =>
  (EX (laug2: (@list Z)) ,
  “ (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )))
  F.
End build_aug_basis_gmp.
End Specs.

Module FnPtrSpec.
Module solve_basis_into_col_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "solve_basis_into_col_gmp" ) ) Specs.solve_basis_into_col_gmp.low_level_spec.
End solve_basis_into_col_gmp.
Module copy_vector_to_col_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "copy_vector_to_col_gmp" ) ) Specs.copy_vector_to_col_gmp.low_level_spec.
End copy_vector_to_col_gmp.
Module gauss_solve_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "gauss_solve_mod_gmp" ) ) Specs.gauss_solve_mod_gmp.low_level_spec.
End gauss_solve_mod_gmp.
Module build_aug_basis_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "build_aug_basis_gmp" ) ) Specs.build_aug_basis_gmp.low_level_spec.
End build_aug_basis_gmp.
End FnPtrSpec.

(*----- Function solve_basis_into_col_gmp -----*)

Definition solve_basis_into_col_gmp_safety_wit_1 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (laug2: (@list Z)) (retval: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH2 : (retval = 0)) (PreH3 : (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH4 : (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (((@Zlength Z) (lx)) = n)) (PreH25 : (0 <= col)) (PreH26 : (col < n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )) (PreH29 : (partial_rep_matrix_cols linv n col B )) (PreH30 : (inverse_cols_prefix_spec zp n A B col )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
  **  (mpz_array a (n * n ) la )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (mpz_array inv (n * n ) linv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_basis_into_col_gmp_safety_wit_2 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (laug2: (@list Z)) (retval: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH2 : (retval = 1)) (PreH3 : (rep_vector lx2 n X )) (PreH4 : (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X )) (PreH5 : (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH6 : (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH7 : (a <> 0)) (PreH8 : (inv <> 0)) (PreH9 : (aug <> 0)) (PreH10 : (x <> 0)) (PreH11 : (p <> 0)) (PreH12 : (a <> inv)) (PreH13 : (a <> aug)) (PreH14 : (a <> x)) (PreH15 : (inv <> aug)) (PreH16 : (inv <> x)) (PreH17 : (aug <> x)) (PreH18 : (0 <= n)) (PreH19 : (n <= 256)) (PreH20 : (2 <= zp)) (PreH21 : (prime zp )) (PreH22 : (0 <= (n * n ))) (PreH23 : ((n * n ) <= INT_MAX)) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((@Zlength Z) (lx)) = n)) (PreH27 : (0 <= col)) (PreH28 : (col < n)) (PreH29 : (rep_matrix la n n A )) (PreH30 : (mat_mod zp n n A )) (PreH31 : (partial_rep_matrix_cols linv n col B )) (PreH32 : (inverse_cols_prefix_spec zp n A B col )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
  **  (mpz_array a (n * n ) la )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (mpz_array inv (n * n ) linv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_basis_into_col_gmp_safety_wit_3 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (laug2: (@list Z)) (retval: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval <> 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval = 0)) (PreH4 : (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH5 : (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (((@Zlength Z) (lx)) = n)) (PreH26 : (0 <= col)) (PreH27 : (col < n)) (PreH28 : (rep_matrix la n n A )) (PreH29 : (mat_mod zp n n A )) (PreH30 : (partial_rep_matrix_cols linv n col B )) (PreH31 : (inverse_cols_prefix_spec zp n A B col )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
  **  (mpz_array a (n * n ) la )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (mpz_array inv (n * n ) linv )
|--
  “ False ”
.

Definition solve_basis_into_col_gmp_safety_wit_4 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (laug2: (@list Z)) (retval: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval = 1)) (PreH4 : (rep_vector lx2 n X )) (PreH5 : (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X )) (PreH6 : (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH7 : (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH8 : (a <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (p <> 0)) (PreH13 : (a <> inv)) (PreH14 : (a <> aug)) (PreH15 : (a <> x)) (PreH16 : (inv <> aug)) (PreH17 : (inv <> x)) (PreH18 : (aug <> x)) (PreH19 : (0 <= n)) (PreH20 : (n <= 256)) (PreH21 : (2 <= zp)) (PreH22 : (prime zp )) (PreH23 : (0 <= (n * n ))) (PreH24 : ((n * n ) <= INT_MAX)) (PreH25 : (0 <= (n * (n + 1 ) ))) (PreH26 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH27 : (((@Zlength Z) (lx)) = n)) (PreH28 : (0 <= col)) (PreH29 : (col < n)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix_cols linv n col B )) (PreH33 : (inverse_cols_prefix_spec zp n A B col )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
  **  (mpz_array a (n * n ) la )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (mpz_array inv (n * n ) linv )
|--
  “ False ”
.

Definition solve_basis_into_col_gmp_safety_wit_5 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (laug2: (@list Z)) (retval: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval = 0)) (PreH4 : (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH5 : (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (((@Zlength Z) (lx)) = n)) (PreH26 : (0 <= col)) (PreH27 : (col < n)) (PreH28 : (rep_matrix la n n A )) (PreH29 : (mat_mod zp n n A )) (PreH30 : (partial_rep_matrix_cols linv n col B )) (PreH31 : (inverse_cols_prefix_spec zp n A B col )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
  **  (mpz_array a (n * n ) la )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (mpz_array inv (n * n ) linv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_basis_into_col_gmp_safety_wit_6 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (M2: matrix) (laug2: (@list Z)) (lx2: (@list Z)) (X: vector) (linv2: (@list Z))  (PreH1 : (partial_rep_matrix_cols linv2 n (col + 1 ) (matrix_set_col (B) (col) (X)) )) (PreH2 : (a <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> inv)) (PreH8 : (a <> aug)) (PreH9 : (a <> x)) (PreH10 : (inv <> aug)) (PreH11 : (inv <> x)) (PreH12 : (aug <> x)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * n ))) (PreH18 : ((n * n ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col < n)) (PreH23 : (rep_matrix la n n A )) (PreH24 : (mat_mod zp n n A )) (PreH25 : (partial_rep_matrix_cols linv n col B )) (PreH26 : (inverse_cols_prefix_spec zp n A B col )) (PreH27 : (rep_matrix laug2 n (n + 1 ) M2 )) (PreH28 : (rep_vector lx2 n X )) (PreH29 : (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X )),
  (mpz_array x n lx2 )
  **  (mpz_array inv (n * n ) linv2 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_basis_into_col_gmp_entail_wit_1 :=
(
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (laug2: (@list Z)) (retval: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval <> 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval = 1)) (PreH4 : (rep_vector lx2 n X )) (PreH5 : (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X )) (PreH6 : (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH7 : (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH8 : (a <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (p <> 0)) (PreH13 : (a <> inv)) (PreH14 : (a <> aug)) (PreH15 : (a <> x)) (PreH16 : (inv <> aug)) (PreH17 : (inv <> x)) (PreH18 : (aug <> x)) (PreH19 : (0 <= n)) (PreH20 : (n <= 256)) (PreH21 : (2 <= zp)) (PreH22 : (prime zp )) (PreH23 : (0 <= (n * n ))) (PreH24 : ((n * n ) <= INT_MAX)) (PreH25 : (0 <= (n * (n + 1 ) ))) (PreH26 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH27 : (((@Zlength Z) (lx)) = n)) (PreH28 : (0 <= col)) (PreH29 : (col < n)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix_cols linv n col B )) (PreH33 : (inverse_cols_prefix_spec zp n A B col )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
|--
  EX (M2_2: matrix)  (laug2_2: (@list Z))  (lx2_2: (@list Z))  (X_2: vector) ,
  “ (a <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> inv) ”
  &&  “ (a <> aug) ”
  &&  “ (a <> x) ”
  &&  “ (inv <> aug) ”
  &&  “ (inv <> x) ”
  &&  “ (aug <> x) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv n col B ) ”
  &&  “ (inverse_cols_prefix_spec zp n A B col ) ”
  &&  “ (rep_matrix laug2_2 n (n + 1 ) M2_2 ) ”
  &&  “ (rep_vector lx2_2 n X_2 ) ”
  &&  “ (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X_2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug2_2 )
  **  (mpz_array x n lx2_2 )
) \/
(
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (laug2: (@list Z)) (retval: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval <> 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval = 1)) (PreH4 : (rep_vector lx2 n X )) (PreH5 : (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X )) (PreH6 : (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH7 : (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH8 : (a <> 0)) (PreH9 : (inv <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (p <> 0)) (PreH13 : (a <> inv)) (PreH14 : (a <> aug)) (PreH15 : (a <> x)) (PreH16 : (inv <> aug)) (PreH17 : (inv <> x)) (PreH18 : (aug <> x)) (PreH19 : (0 <= n)) (PreH20 : (n <= 256)) (PreH21 : (2 <= zp)) (PreH22 : (prime zp )) (PreH23 : (0 <= (n * n ))) (PreH24 : ((n * n ) <= INT_MAX)) (PreH25 : (0 <= (n * (n + 1 ) ))) (PreH26 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH27 : (((@Zlength Z) (lx)) = n)) (PreH28 : (0 <= col)) (PreH29 : (col < n)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix_cols linv n col B )) (PreH33 : (inverse_cols_prefix_spec zp n A B col )),
  TT && emp 
|--
  EX (M2_2: matrix)  (X_2: vector) ,
  “ (rep_vector lx2 ((@Zlength Z) (lx)) X_2 ) ”
  &&  “ (gauss_success zp ((@Zlength Z) (lx)) (matrix_aug_basis (((@Zlength Z) (lx))) (A) (col)) X_2 ) ”
  &&  emp
).

Definition solve_basis_into_col_gmp_return_wit_1 :=
(
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (M2: matrix) (laug2: (@list Z)) (lx2: (@list Z)) (X: vector) (linv2: (@list Z))  (PreH1 : (partial_rep_matrix_cols linv2 n (col + 1 ) (matrix_set_col (B) (col) (X)) )) (PreH2 : (a <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> inv)) (PreH8 : (a <> aug)) (PreH9 : (a <> x)) (PreH10 : (inv <> aug)) (PreH11 : (inv <> x)) (PreH12 : (aug <> x)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * n ))) (PreH18 : ((n * n ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col < n)) (PreH23 : (rep_matrix la n n A )) (PreH24 : (mat_mod zp n n A )) (PreH25 : (partial_rep_matrix_cols linv n col B )) (PreH26 : (inverse_cols_prefix_spec zp n A B col )) (PreH27 : (rep_matrix laug2 n (n + 1 ) M2 )) (PreH28 : (rep_vector lx2 n X )) (PreH29 : (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X )),
  (mpz_array x n lx2 )
  **  (mpz_array inv (n * n ) linv2 )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
|--
  EX (linv2_2: (@list Z))  (laug2_2: (@list Z))  (lx2_2: (@list Z))  (Inv2: matrix) ,
  “ (1 = 1) ”
  &&  “ (partial_rep_matrix_cols linv2_2 n (col + 1 ) Inv2 ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2_2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2_2 )
  **  (mpz_array x n lx2_2 )
) \/
(
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (M2: matrix) (laug2: (@list Z)) (lx2: (@list Z)) (X: vector) (linv2: (@list Z))  (PreH1 : (partial_rep_matrix_cols linv2 n (col + 1 ) (matrix_set_col (B) (col) (X)) )) (PreH2 : (a <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> inv)) (PreH8 : (a <> aug)) (PreH9 : (a <> x)) (PreH10 : (inv <> aug)) (PreH11 : (inv <> x)) (PreH12 : (aug <> x)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * n ))) (PreH18 : ((n * n ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col < n)) (PreH23 : (rep_matrix la n n A )) (PreH24 : (mat_mod zp n n A )) (PreH25 : (partial_rep_matrix_cols linv n col B )) (PreH26 : (inverse_cols_prefix_spec zp n A B col )) (PreH27 : (rep_matrix laug2 n (n + 1 ) M2 )) (PreH28 : (rep_vector lx2 n X )) (PreH29 : (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X )),
  TT && emp 
|--
  EX (Inv2: matrix) ,
  “ (partial_rep_matrix_cols linv2 n (col + 1 ) Inv2 ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) ) ”
  &&  emp
).

Definition solve_basis_into_col_gmp_return_wit_2 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (laug2: (@list Z)) (retval: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval = 0)) (PreH4 : (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH5 : (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (((@Zlength Z) (lx)) = n)) (PreH26 : (0 <= col)) (PreH27 : (col < n)) (PreH28 : (rep_matrix la n n A )) (PreH29 : (mat_mod zp n n A )) (PreH30 : (partial_rep_matrix_cols linv n col B )) (PreH31 : (inverse_cols_prefix_spec zp n A B col )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
  **  (mpz_array x n lx2 )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
|--
  EX (linv2: (@list Z))  (laug2_2: (@list Z))  (lx2_2: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (partial_rep_matrix_cols linv2 n col B ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2_2 )
  **  (mpz_array x n lx2_2 )
.

Definition solve_basis_into_col_gmp_partial_solve_wit_1 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z)  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (lx)) = n)) (PreH21 : (0 <= col)) (PreH22 : (col < n)) (PreH23 : (rep_matrix la n n A )) (PreH24 : (mat_mod zp n n A )) (PreH25 : (partial_rep_matrix_cols linv n col B )) (PreH26 : (inverse_cols_prefix_spec zp n A B col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )
|--
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (a <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> inv) ”
  &&  “ (a <> aug) ”
  &&  “ (a <> x) ”
  &&  “ (inv <> aug) ”
  &&  “ (inv <> x) ”
  &&  “ (aug <> x) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv n col B ) ”
  &&  “ (inverse_cols_prefix_spec zp n A B col ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array x n lx )
.

Definition solve_basis_into_col_gmp_partial_solve_wit_2 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (laug2: (@list Z))  (PreH1 : (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH2 : (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) )) (PreH3 : (a <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (x <> 0)) (PreH7 : (p <> 0)) (PreH8 : (a <> inv)) (PreH9 : (a <> aug)) (PreH10 : (a <> x)) (PreH11 : (inv <> aug)) (PreH12 : (inv <> x)) (PreH13 : (aug <> x)) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * n ))) (PreH19 : ((n * n ) <= INT_MAX)) (PreH20 : (0 <= (n * (n + 1 ) ))) (PreH21 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH22 : (((@Zlength Z) (lx)) = n)) (PreH23 : (0 <= col)) (PreH24 : (col < n)) (PreH25 : (rep_matrix la n n A )) (PreH26 : (mat_mod zp n n A )) (PreH27 : (partial_rep_matrix_cols linv n col B )) (PreH28 : (inverse_cols_prefix_spec zp n A B col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array x n lx )
|--
  “ (aug <> 0) ”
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
  &&  “ (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  “ (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  “ (a <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> inv) ”
  &&  “ (a <> aug) ”
  &&  “ (a <> x) ”
  &&  “ (inv <> aug) ”
  &&  “ (inv <> x) ”
  &&  “ (aug <> x) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv n col B ) ”
  &&  “ (inverse_cols_prefix_spec zp n A B col ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
.

Definition solve_basis_into_col_gmp_partial_solve_wit_3 :=
forall (A: matrix) (B: matrix) (la: (@list Z)) (linv: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (inv: Z) (aug: Z) (x: Z) (M2: matrix) (laug2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (0 <= col)) (PreH21 : (col < n)) (PreH22 : (rep_matrix la n n A )) (PreH23 : (mat_mod zp n n A )) (PreH24 : (partial_rep_matrix_cols linv n col B )) (PreH25 : (inverse_cols_prefix_spec zp n A B col )) (PreH26 : (rep_matrix laug2 n (n + 1 ) M2 )) (PreH27 : (rep_vector lx2 n X )) (PreH28 : (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
|--
  “ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (partial_rep_matrix_cols linv n col B ) ”
  &&  “ (a <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> inv) ”
  &&  “ (a <> aug) ”
  &&  “ (a <> x) ”
  &&  “ (inv <> aug) ”
  &&  “ (inv <> x) ”
  &&  “ (aug <> x) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv n col B ) ”
  &&  “ (inverse_cols_prefix_spec zp n A B col ) ”
  &&  “ (rep_matrix laug2 n (n + 1 ) M2 ) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n (matrix_aug_basis (n) (A) (col)) X ) ”
  &&  (mpz_array x n lx2 )
  **  (mpz_array inv (n * n ) linv )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_solve_basis_into_col_gmp_safety_wit_1 : solve_basis_into_col_gmp_safety_wit_1.
Axiom proof_of_solve_basis_into_col_gmp_safety_wit_2 : solve_basis_into_col_gmp_safety_wit_2.
Axiom proof_of_solve_basis_into_col_gmp_safety_wit_3 : solve_basis_into_col_gmp_safety_wit_3.
Axiom proof_of_solve_basis_into_col_gmp_safety_wit_4 : solve_basis_into_col_gmp_safety_wit_4.
Axiom proof_of_solve_basis_into_col_gmp_safety_wit_5 : solve_basis_into_col_gmp_safety_wit_5.
Axiom proof_of_solve_basis_into_col_gmp_safety_wit_6 : solve_basis_into_col_gmp_safety_wit_6.
Axiom proof_of_solve_basis_into_col_gmp_entail_wit_1 : solve_basis_into_col_gmp_entail_wit_1.
Axiom proof_of_solve_basis_into_col_gmp_return_wit_1 : solve_basis_into_col_gmp_return_wit_1.
Axiom proof_of_solve_basis_into_col_gmp_return_wit_2 : solve_basis_into_col_gmp_return_wit_2.
Axiom proof_of_solve_basis_into_col_gmp_partial_solve_wit_1 : solve_basis_into_col_gmp_partial_solve_wit_1.
Axiom proof_of_solve_basis_into_col_gmp_partial_solve_wit_2 : solve_basis_into_col_gmp_partial_solve_wit_2.
Axiom proof_of_solve_basis_into_col_gmp_partial_solve_wit_3 : solve_basis_into_col_gmp_partial_solve_wit_3.

End VC_Correct.
