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
Module matrix_inverse_gmp.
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
  &&  “ (((@Zlength Z) (laug)) = (n * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )))
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as inv), ((_ as aug), (_ as x)))))) retval =>
(orp
  (EX (linv2: (@list Z))  (laug2: (@list Z))  (lx2: (@list Z)) ,
  “ (retval = 0) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 ))
  (EX (linv2_2: (@list Z))  (laug2_2: (@list Z))  (lx2_2: (@list Z))  (Bres: matrix) ,
  “ (retval = 1) ”
  &&  “ (rep_matrix linv2_2 n n Bres ) ”
  &&  “ (matrix_inverse_success zp n A Bres ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2_2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2_2 )
  **  (mpz_array x n lx2_2 ))))
  F.
End matrix_inverse_gmp.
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
End Specs.

Module FnPtrSpec.
Module matrix_inverse_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "matrix_inverse_gmp" ) ) Specs.matrix_inverse_gmp.low_level_spec.
End matrix_inverse_gmp.
Module build_inverse_cols_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "build_inverse_cols_gmp" ) ) Specs.build_inverse_cols_gmp.low_level_spec.
End build_inverse_cols_gmp.
End FnPtrSpec.

(*----- Function matrix_inverse_gmp -----*)

Definition matrix_inverse_gmp_safety_wit_1 :=
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z))  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> exists (Bres : matrix), ((rep_matrix linv2 n n Bres ) /\ (matrix_inverse_success zp n A Bres )))) (PreH4 : (a <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (p <> 0)) (PreH9 : (a <> inv)) (PreH10 : (a <> aug)) (PreH11 : (a <> x)) (PreH12 : (inv <> aug)) (PreH13 : (inv <> x)) (PreH14 : (aug <> x)) (PreH15 : (0 <= n)) (PreH16 : (n <= 256)) (PreH17 : (2 <= zp)) (PreH18 : (prime zp )) (PreH19 : (0 <= (n * n ))) (PreH20 : ((n * n ) <= INT_MAX)) (PreH21 : (0 <= (n * (n + 1 ) ))) (PreH22 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH23 : (((@Zlength Z) (linv)) = (n * n ))) (PreH24 : (((@Zlength Z) (laug)) = (n * (n + 1 ) ))) (PreH25 : (((@Zlength Z) (lx)) = n)) (PreH26 : (rep_matrix la n n A )) (PreH27 : (mat_mod zp n n A )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition matrix_inverse_gmp_safety_wit_2 :=
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z))  (PreH1 : (retval <> 1)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> exists (Bres : matrix), ((rep_matrix linv2 n n Bres ) /\ (matrix_inverse_success zp n A Bres )))) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (((@Zlength Z) (linv)) = (n * n ))) (PreH25 : (((@Zlength Z) (laug)) = (n * (n + 1 ) ))) (PreH26 : (((@Zlength Z) (lx)) = n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matrix_inverse_gmp_safety_wit_3 :=
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> exists (Bres : matrix), ((rep_matrix linv2 n n Bres ) /\ (matrix_inverse_success zp n A Bres )))) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (((@Zlength Z) (linv)) = (n * n ))) (PreH25 : (((@Zlength Z) (laug)) = (n * (n + 1 ) ))) (PreH26 : (((@Zlength Z) (lx)) = n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition matrix_inverse_gmp_return_wit_1 :=
(
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> exists (Bres_2 : matrix), ((rep_matrix linv2 n n Bres_2 ) /\ (matrix_inverse_success zp n A Bres_2 )))) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (((@Zlength Z) (linv)) = (n * n ))) (PreH25 : (((@Zlength Z) (laug)) = (n * (n + 1 ) ))) (PreH26 : (((@Zlength Z) (lx)) = n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
|--
  EX (linv2_2: (@list Z))  (laug2_2: (@list Z))  (lx2_2: (@list Z))  (Bres: matrix) ,
  “ (1 = 1) ”
  &&  “ (rep_matrix linv2_2 n n Bres ) ”
  &&  “ (matrix_inverse_success zp n A Bres ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2_2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2_2 )
  **  (mpz_array x n lx2_2 )
) \/
(
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (retval: Z) (linv2: (@list Z))  (PreH1 : (retval = 1)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> exists (Bres_2 : matrix), ((rep_matrix linv2 n n Bres_2 ) /\ (matrix_inverse_success zp n A Bres_2 )))) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (((@Zlength Z) (linv)) = (n * n ))) (PreH25 : (((@Zlength Z) (laug)) = (n * (n + 1 ) ))) (PreH26 : (((@Zlength Z) (lx)) = n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )),
  TT && emp 
|--
  EX (Bres: matrix) ,
  “ (rep_matrix linv2 ((@Zlength Z) (lx)) ((@Zlength Z) (lx)) Bres ) ”
  &&  “ (matrix_inverse_success zp ((@Zlength Z) (lx)) A Bres ) ”
  &&  emp
).

Definition matrix_inverse_gmp_return_wit_2 :=
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z) (retval: Z) (linv2: (@list Z)) (laug2: (@list Z)) (lx2: (@list Z))  (PreH1 : (retval <> 1)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval = 1) -> exists (Bres : matrix), ((rep_matrix linv2 n n Bres ) /\ (matrix_inverse_success zp n A Bres )))) (PreH5 : (a <> 0)) (PreH6 : (inv <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (p <> 0)) (PreH10 : (a <> inv)) (PreH11 : (a <> aug)) (PreH12 : (a <> x)) (PreH13 : (inv <> aug)) (PreH14 : (inv <> x)) (PreH15 : (aug <> x)) (PreH16 : (0 <= n)) (PreH17 : (n <= 256)) (PreH18 : (2 <= zp)) (PreH19 : (prime zp )) (PreH20 : (0 <= (n * n ))) (PreH21 : ((n * n ) <= INT_MAX)) (PreH22 : (0 <= (n * (n + 1 ) ))) (PreH23 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH24 : (((@Zlength Z) (linv)) = (n * n ))) (PreH25 : (((@Zlength Z) (laug)) = (n * (n + 1 ) ))) (PreH26 : (((@Zlength Z) (lx)) = n)) (PreH27 : (rep_matrix la n n A )) (PreH28 : (mat_mod zp n n A )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )
|--
  EX (linv2_2: (@list Z))  (laug2_2: (@list Z))  (lx2_2: (@list Z)) ,
  “ (0 = 0) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2_2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2_2 )
  **  (mpz_array x n lx2_2 )
.

Definition matrix_inverse_gmp_partial_solve_wit_1 :=
forall (A: matrix) (la: (@list Z)) (linv: (@list Z)) (laug: (@list Z)) (lx: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (inv: Z) (aug: Z) (x: Z)  (PreH1 : (a <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (x <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> inv)) (PreH7 : (a <> aug)) (PreH8 : (a <> x)) (PreH9 : (inv <> aug)) (PreH10 : (inv <> x)) (PreH11 : (aug <> x)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * n ))) (PreH17 : ((n * n ) <= INT_MAX)) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((@Zlength Z) (linv)) = (n * n ))) (PreH21 : (((@Zlength Z) (laug)) = (n * (n + 1 ) ))) (PreH22 : (((@Zlength Z) (lx)) = n)) (PreH23 : (rep_matrix la n n A )) (PreH24 : (mat_mod zp n n A )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )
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
  &&  “ (((@Zlength Z) (linv)) = (n * n )) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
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
  &&  “ (((@Zlength Z) (linv)) = (n * n )) ”
  &&  “ (((@Zlength Z) (laug)) = (n * (n + 1 ) )) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_matrix_inverse_gmp_safety_wit_1 : matrix_inverse_gmp_safety_wit_1.
Axiom proof_of_matrix_inverse_gmp_safety_wit_2 : matrix_inverse_gmp_safety_wit_2.
Axiom proof_of_matrix_inverse_gmp_safety_wit_3 : matrix_inverse_gmp_safety_wit_3.
Axiom proof_of_matrix_inverse_gmp_return_wit_1 : matrix_inverse_gmp_return_wit_1.
Axiom proof_of_matrix_inverse_gmp_return_wit_2 : matrix_inverse_gmp_return_wit_2.
Axiom proof_of_matrix_inverse_gmp_partial_solve_wit_1 : matrix_inverse_gmp_partial_solve_wit_1.

End VC_Correct.
