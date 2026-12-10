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
Module build_inverse_cols_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (A: matrix),
ALL (la: (@list Z)),
ALL (linv: (@list Z)),
ALL (laug: (@list Z)),
ALL (lx: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as inv), ((_ as aug), (_ as x)))))) =>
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
  &&  “ (((@Zlength Z) (linv)) = (n * n )) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )))
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as inv), ((_ as aug), (_ as x)))))) retval =>
  (EX (linv2: (@list Z))  (laug2: (@list Z))  (lx2: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) -> exists (Bres : matrix), ((rep_matrix linv2 n n Bres ) /\ (matrix_inverse_success zp n A Bres ))) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )))
  F.
End build_inverse_cols_gmp.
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
End Specs.

Module FnPtrSpec.
Module build_inverse_cols_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "build_inverse_cols_gmp" ) ) Specs.build_inverse_cols_gmp.low_level_spec.
End build_inverse_cols_gmp.
Module solve_basis_into_col_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "solve_basis_into_col_gmp" ) ) Specs.solve_basis_into_col_gmp.low_level_spec.
End solve_basis_into_col_gmp.
End FnPtrSpec.

(*----- Function build_inverse_cols_gmp -----*)

Definition build_inverse_cols_gmp_safety_wit_1 :=
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z)  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (linv)) = (n * n ))) (PreH21 : (((@Zlength Z) (lx)) = n)) (PreH22 : (rep_matrix la n n A )) (PreH23 : (mat_mod zp n n A )),
  ((( &( "col" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_inverse_cols_gmp_safety_wit_2 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z))  (PreH1 : (retval = 0)) (PreH2 : (partial_rep_matrix_cols linv2 n col Bcur )) (PreH3 : (col < n)) (PreH4 : (a <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (a <> inv)) (PreH10 : (a <> aug)) (PreH11 : (a <> x)) (PreH12 : (inv <> aug)) (PreH13 : (inv <> x)) (PreH14 : (aug <> x)) (PreH15 : (0 <= n)) (PreH16 : (n <= 256)) (PreH17 : (2 <= zp)) (PreH18 : (prime zp )) (PreH19 : (0 <= (n * n ))) (PreH20 : ((n * n ) <= INT_MAX)) (PreH21 : (0 <= (n * (n + 1 ) ))) (PreH22 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH23 : (0 <= col)) (PreH24 : (col <= n)) (PreH25 : (rep_matrix la n n A )) (PreH26 : (mat_mod zp n n A )) (PreH27 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH28 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_inverse_cols_gmp_safety_wit_3 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z)) (Inv2: matrix)  (PreH1 : (retval = 1)) (PreH2 : (partial_rep_matrix_cols linv2 n (col + 1 ) Inv2 )) (PreH3 : (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) )) (PreH4 : (col < n)) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (0 <= col)) (PreH25 : (col <= n)) (PreH26 : (rep_matrix la n n A )) (PreH27 : (mat_mod zp n n A )) (PreH28 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH29 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_inverse_cols_gmp_safety_wit_4 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z))  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (partial_rep_matrix_cols linv2 n col Bcur )) (PreH4 : (col < n)) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (0 <= col)) (PreH25 : (col <= n)) (PreH26 : (rep_matrix la n n A )) (PreH27 : (mat_mod zp n n A )) (PreH28 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH29 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
|--
  “ False ”
.

Definition build_inverse_cols_gmp_safety_wit_5 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z)) (Inv2: matrix)  (PreH1 : (retval = 0)) (PreH2 : (retval = 1)) (PreH3 : (partial_rep_matrix_cols linv2 n (col + 1 ) Inv2 )) (PreH4 : (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) )) (PreH5 : (col < n)) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (0 <= col)) (PreH26 : (col <= n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )) (PreH29 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH30 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
|--
  “ False ”
.

Definition build_inverse_cols_gmp_safety_wit_6 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z))  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (partial_rep_matrix_cols linv2 n col Bcur )) (PreH4 : (col < n)) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (0 <= col)) (PreH25 : (col <= n)) (PreH26 : (rep_matrix la n n A )) (PreH27 : (mat_mod zp n n A )) (PreH28 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH29 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_inverse_cols_gmp_safety_wit_7 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z)) (Inv2: matrix)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (partial_rep_matrix_cols linv2 n (col + 1 ) Inv2 )) (PreH4 : (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) )) (PreH5 : (col < n)) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (0 <= col)) (PreH26 : (col <= n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )) (PreH29 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH30 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
|--
  “ ((col + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (col + 1 )) ”
.

Definition build_inverse_cols_gmp_safety_wit_8 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z)) (Inv2: matrix)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (partial_rep_matrix_cols linv2 n (col + 1 ) Inv2 )) (PreH4 : (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) )) (PreH5 : (col < n)) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (0 <= col)) (PreH26 : (col <= n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )) (PreH29 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH30 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_inverse_cols_gmp_safety_wit_9 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (col: Z) (Bfin: matrix) (linv_fin: (@list Z)) (laug_cur: (@list Z)) (lx_cur: (@list Z))  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (col = n)) (PreH21 : (rep_matrix la n n A )) (PreH22 : (mat_mod zp n n A )) (PreH23 : (rep_matrix linv_fin n n Bfin )) (PreH24 : (inverse_cols_prefix_spec zp n A Bfin n )) (PreH25 : (matrix_inverse_success zp n A Bfin )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_fin )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_inverse_cols_gmp_entail_wit_1 :=
(
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z)  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (linv)) = (n * n ))) (PreH21 : (((@Zlength Z) (lx)) = n)) (PreH22 : (rep_matrix la n n A )) (PreH23 : (mat_mod zp n n A )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )
|--
  EX (Bcur: matrix)  (linv_cur: (@list Z))  (laug_cur: (@list Z))  (lx_cur: (@list Z)) ,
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
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv_cur n 0 Bcur ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Bcur 0 ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_cur )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
) \/
(
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z)  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (linv)) = (n * n ))) (PreH21 : (((@Zlength Z) (lx)) = n)) (PreH22 : (rep_matrix la n n A )) (PreH23 : (mat_mod zp n n A )),
  TT && emp 
|--
  EX (Bcur: matrix) ,
  “ (0 <= 0) ”
  &&  “ (partial_rep_matrix_cols linv ((@Zlength Z) (lx)) 0 Bcur ) ”
  &&  “ (inverse_cols_prefix_spec zp ((@Zlength Z) (lx)) A Bcur 0 ) ”
  &&  emp
).

Definition build_inverse_cols_gmp_entail_wit_2 :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z)) (Inv2: matrix)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (partial_rep_matrix_cols linv2 n (col + 1 ) Inv2 )) (PreH4 : (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) )) (PreH5 : (col < n)) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (0 <= col)) (PreH26 : (col <= n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )) (PreH29 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH30 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
|--
  EX (Bcur_2: matrix)  (linv_cur_2: (@list Z))  (laug_cur: (@list Z))  (lx_cur: (@list Z)) ,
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
  &&  “ (0 <= (col + 1 )) ”
  &&  “ ((col + 1 ) <= n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv_cur_2 n (col + 1 ) Bcur_2 ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Bcur_2 (col + 1 ) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_cur_2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (Inv2: matrix)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (partial_rep_matrix_cols linv2 n (col + 1 ) Inv2 )) (PreH4 : (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) )) (PreH5 : (col < n)) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (0 <= col)) (PreH26 : (col <= n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )) (PreH29 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH30 : (inverse_cols_prefix_spec zp n A Bcur col )),
  TT && emp 
|--
  EX (Bcur_2: matrix) ,
  “ (0 <= (col + 1 )) ”
  &&  “ ((col + 1 ) <= n) ”
  &&  “ (partial_rep_matrix_cols linv2 n (col + 1 ) Bcur_2 ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Bcur_2 (col + 1 ) ) ”
  &&  emp
).

Definition build_inverse_cols_gmp_entail_wit_3 :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (col: Z) (Bcur: matrix) (linv_cur: (@list Z)) (laug_cur: (@list Z)) (lx_cur: (@list Z))  (PreH1 : (col >= n)) (PreH2 : (a <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> inv)) (PreH8 : (a <> aug)) (PreH9 : (a <> x)) (PreH10 : (inv <> aug)) (PreH11 : (inv <> x)) (PreH12 : (aug <> x)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * n ))) (PreH18 : ((n * n ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col <= n)) (PreH23 : (rep_matrix la n n A )) (PreH24 : (mat_mod zp n n A )) (PreH25 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH26 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_cur )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
|--
  EX (Bfin: matrix)  (linv_fin: (@list Z))  (laug_cur_2: (@list Z))  (lx_cur_2: (@list Z)) ,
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
  &&  “ (col = n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (rep_matrix linv_fin n n Bfin ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Bfin n ) ”
  &&  “ (matrix_inverse_success zp n A Bfin ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_fin )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur_2 )
  **  (mpz_array x n lx_cur_2 )
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (col: Z) (Bcur: matrix) (linv_cur: (@list Z))  (PreH1 : (col >= n)) (PreH2 : (a <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> inv)) (PreH8 : (a <> aug)) (PreH9 : (a <> x)) (PreH10 : (inv <> aug)) (PreH11 : (inv <> x)) (PreH12 : (aug <> x)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * n ))) (PreH18 : ((n * n ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col <= n)) (PreH23 : (rep_matrix la n n A )) (PreH24 : (mat_mod zp n n A )) (PreH25 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH26 : (inverse_cols_prefix_spec zp n A Bcur col )),
  TT && emp 
|--
  EX (Bfin: matrix) ,
  “ (col = n) ”
  &&  “ (rep_matrix linv_cur n n Bfin ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Bfin n ) ”
  &&  “ (matrix_inverse_success zp n A Bfin ) ”
  &&  emp
).

Definition build_inverse_cols_gmp_return_wit_1 :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (col: Z) (Bfin: matrix) (linv_fin: (@list Z)) (laug_cur: (@list Z)) (lx_cur: (@list Z))  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (col = n)) (PreH21 : (rep_matrix la n n A )) (PreH22 : (mat_mod zp n n A )) (PreH23 : (rep_matrix linv_fin n n Bfin )) (PreH24 : (inverse_cols_prefix_spec zp n A Bfin n )) (PreH25 : (matrix_inverse_success zp n A Bfin )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_fin )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
|--
  EX (linv2: (@list Z))  (laug2: (@list Z))  (lx2: (@list Z)) ,
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 = 1) -> exists (Bres : matrix), ((rep_matrix linv2 n n Bres ) /\ (matrix_inverse_success zp n A Bres ))) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (col: Z) (Bfin: matrix) (linv_fin: (@list Z))  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (col = n)) (PreH21 : (rep_matrix la n n A )) (PreH22 : (mat_mod zp n n A )) (PreH23 : (rep_matrix linv_fin n n Bfin )) (PreH24 : (inverse_cols_prefix_spec zp n A Bfin n )) (PreH25 : (matrix_inverse_success zp n A Bfin )),
  TT && emp 
|--
  “ ((1 = 1) -> exists (Bres : matrix), ((rep_matrix linv_fin n n Bres ) /\ (matrix_inverse_success zp n A Bres ))) ”
  &&  emp
).

Definition build_inverse_cols_gmp_return_wit_1_split_goal_1 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (col: Z) (Bfin: matrix) (linv_fin: (@list Z))  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (col = n)) (PreH21 : (rep_matrix la n n A )) (PreH22 : (mat_mod zp n n A )) (PreH23 : (rep_matrix linv_fin n n Bfin )) (PreH24 : (inverse_cols_prefix_spec zp n A Bfin n )) (PreH25 : (matrix_inverse_success zp n A Bfin )),
  ((1 = 1) -> exists (Bres : matrix), ((rep_matrix linv_fin n n Bres ) /\ (matrix_inverse_success zp n A Bres )))
.

Definition build_inverse_cols_gmp_return_wit_2 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (col: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z))  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (partial_rep_matrix_cols linv2 n col Bcur )) (PreH4 : (col < n)) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (0 <= col)) (PreH25 : (col <= n)) (PreH26 : (rep_matrix la n n A )) (PreH27 : (mat_mod zp n n A )) (PreH28 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH29 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
|--
  EX (linv2_2: (@list Z))  (laug2_2: (@list Z))  (lx2_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) -> exists (Bres : matrix), ((rep_matrix linv2_2 n n Bres ) /\ (matrix_inverse_success zp n A Bres ))) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2_2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2_2 )
  **  (mpz_array x n lx2_2 )
.

Definition build_inverse_cols_gmp_partial_solve_wit_1_pure :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (laug_cur: (@list Z)) (lx_cur: (@list Z)) (col: Z)  (PreH1 : (col < n)) (PreH2 : (a <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> inv)) (PreH8 : (a <> aug)) (PreH9 : (a <> x)) (PreH10 : (inv <> aug)) (PreH11 : (inv <> x)) (PreH12 : (aug <> x)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * n ))) (PreH18 : ((n * n ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col <= n)) (PreH23 : (rep_matrix la n n A )) (PreH24 : (mat_mod zp n n A )) (PreH25 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH26 : (inverse_cols_prefix_spec zp n A Bcur col )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_cur )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
|--
  “ (((@Zlength Z) (lx_cur)) = n) ”
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (laug_cur: (@list Z)) (lx_cur: (@list Z)) (col: Z)  (PreH1 : (col <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (col >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (col < n)) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (0 <= col)) (PreH26 : (col <= n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )) (PreH29 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH30 : (inverse_cols_prefix_spec zp n A Bcur col )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_cur )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
|--
  “ (((@Zlength Z) (lx_cur)) = n) ”
).

Definition build_inverse_cols_gmp_partial_solve_wit_1_pure_split_goal_1 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (laug_cur: (@list Z)) (lx_cur: (@list Z)) (col: Z)  (PreH1 : (col <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (col >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (col < n)) (PreH6 : (a <> 0)) (PreH7 : (inv <> 0)) (PreH8 : (aug <> 0)) (PreH9 : (x <> 0)) (PreH10 : (p <> 0)) (PreH11 : (a <> inv)) (PreH12 : (a <> aug)) (PreH13 : (a <> x)) (PreH14 : (inv <> aug)) (PreH15 : (inv <> x)) (PreH16 : (aug <> x)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * n ))) (PreH22 : ((n * n ) <= INT_MAX)) (PreH23 : (0 <= (n * (n + 1 ) ))) (PreH24 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH25 : (0 <= col)) (PreH26 : (col <= n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )) (PreH29 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH30 : (inverse_cols_prefix_spec zp n A Bcur col )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_cur )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
|--
  “ (((@Zlength Z) (lx_cur)) = n) ”
.

Definition build_inverse_cols_gmp_partial_solve_wit_1_aux :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (Bcur: matrix) (linv_cur: (@list Z)) (laug_cur: (@list Z)) (lx_cur: (@list Z)) (col: Z)  (PreH1 : (col < n)) (PreH2 : (a <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (x <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> inv)) (PreH8 : (a <> aug)) (PreH9 : (a <> x)) (PreH10 : (inv <> aug)) (PreH11 : (inv <> x)) (PreH12 : (aug <> x)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * n ))) (PreH18 : ((n * n ) <= INT_MAX)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (0 <= col)) (PreH22 : (col <= n)) (PreH23 : (rep_matrix la n n A )) (PreH24 : (mat_mod zp n n A )) (PreH25 : (partial_rep_matrix_cols linv_cur n col Bcur )) (PreH26 : (inverse_cols_prefix_spec zp n A Bcur col )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_cur )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
|--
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
  &&  “ (((@Zlength Z) (lx_cur)) = n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv_cur n col Bcur ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Bcur col ) ”
  &&  “ (col < n) ”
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
  &&  “ (col <= n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv_cur n col Bcur ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Bcur col ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv_cur )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
  **  (mpz_array x n lx_cur )
.

Definition build_inverse_cols_gmp_partial_solve_wit_1 := build_inverse_cols_gmp_partial_solve_wit_1_pure -> build_inverse_cols_gmp_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_build_inverse_cols_gmp_safety_wit_1 : build_inverse_cols_gmp_safety_wit_1.
Axiom proof_of_build_inverse_cols_gmp_safety_wit_2 : build_inverse_cols_gmp_safety_wit_2.
Axiom proof_of_build_inverse_cols_gmp_safety_wit_3 : build_inverse_cols_gmp_safety_wit_3.
Axiom proof_of_build_inverse_cols_gmp_safety_wit_4 : build_inverse_cols_gmp_safety_wit_4.
Axiom proof_of_build_inverse_cols_gmp_safety_wit_5 : build_inverse_cols_gmp_safety_wit_5.
Axiom proof_of_build_inverse_cols_gmp_safety_wit_6 : build_inverse_cols_gmp_safety_wit_6.
Axiom proof_of_build_inverse_cols_gmp_safety_wit_7 : build_inverse_cols_gmp_safety_wit_7.
Axiom proof_of_build_inverse_cols_gmp_safety_wit_8 : build_inverse_cols_gmp_safety_wit_8.
Axiom proof_of_build_inverse_cols_gmp_safety_wit_9 : build_inverse_cols_gmp_safety_wit_9.
Axiom proof_of_build_inverse_cols_gmp_entail_wit_1 : build_inverse_cols_gmp_entail_wit_1.
Axiom proof_of_build_inverse_cols_gmp_entail_wit_2 : build_inverse_cols_gmp_entail_wit_2.
Axiom proof_of_build_inverse_cols_gmp_entail_wit_3 : build_inverse_cols_gmp_entail_wit_3.
Axiom proof_of_build_inverse_cols_gmp_return_wit_1 : build_inverse_cols_gmp_return_wit_1.
Axiom proof_of_build_inverse_cols_gmp_return_wit_2 : build_inverse_cols_gmp_return_wit_2.
Axiom proof_of_build_inverse_cols_gmp_partial_solve_wit_1_pure : build_inverse_cols_gmp_partial_solve_wit_1_pure.
Axiom proof_of_build_inverse_cols_gmp_partial_solve_wit_1 : build_inverse_cols_gmp_partial_solve_wit_1.

End VC_Correct.
