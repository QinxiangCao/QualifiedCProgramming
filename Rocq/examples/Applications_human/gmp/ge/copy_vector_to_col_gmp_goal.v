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
End Specs.

Module FnPtrSpec.
Module copy_vector_to_col_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "copy_vector_to_col_gmp" ) ) Specs.copy_vector_to_col_gmp.low_level_spec.
End copy_vector_to_col_gmp.
Module mpz_set.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End mpz_set.
End FnPtrSpec.

(*----- Function copy_vector_to_col_gmp -----*)

Definition copy_vector_to_col_gmp_safety_wit_1 :=
forall (B: matrix) (X: vector) (linv: (@list Z)) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z)  (PreH1 : (x <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (x <> inv)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (0 <= (n * n ))) (PreH7 : ((n * n ) <= INT_MAX)) (PreH8 : (0 <= col)) (PreH9 : (col < n)) (PreH10 : (rep_vector lx n X )) (PreH11 : (partial_rep_matrix_cols linv n col B )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_vector_to_col_gmp_safety_wit_2 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (i >= n)) (PreH16 : (INT_MIN <= ((i * n ) + col ))) (PreH17 : (((i * n ) + col ) <= INT_MAX)) (PreH18 : (rep_vector lx n X )) (PreH19 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_3 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (i >= n)) (PreH16 : (i >= n)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_4 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (INT_MIN <= ((i * n ) + col ))) (PreH18 : (((i * n ) + col ) <= INT_MAX)) (PreH19 : (rep_vector lx n X )) (PreH20 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_5 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (i >= n)) (PreH18 : (rep_vector lx n X )) (PreH19 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_6 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (i >= n)) (PreH18 : (rep_vector lx n X )) (PreH19 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_7 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (i >= n)) (PreH15 : (INT_MIN <= ((i * n ) + col ))) (PreH16 : (((i * n ) + col ) <= INT_MAX)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_8 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (i >= n)) (PreH15 : (i >= n)) (PreH16 : (rep_vector lx n X )) (PreH17 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_9 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (INT_MIN <= ((i * n ) + col ))) (PreH17 : (((i * n ) + col ) <= INT_MAX)) (PreH18 : (rep_vector lx n X )) (PreH19 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_10 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (INT_MIN <= ((i * n ) + col ))) (PreH17 : (((i * n ) + col ) <= INT_MAX)) (PreH18 : (rep_vector lx n X )) (PreH19 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_11 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i >= n)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_12 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (i >= n)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ False ”
.

Definition copy_vector_to_col_gmp_safety_wit_13 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (INT_MIN <= ((i * n ) + col ))) (PreH18 : (((i * n ) + col ) <= INT_MAX)) (PreH19 : (rep_vector lx n X )) (PreH20 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ (((i * n ) + col ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * n ) + col )) ”
.

Definition copy_vector_to_col_gmp_safety_wit_14 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (INT_MIN <= ((i * n ) + col ))) (PreH18 : (((i * n ) + col ) <= INT_MAX)) (PreH19 : (rep_vector lx n X )) (PreH20 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ ((i * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * n )) ”
.

Definition copy_vector_to_col_gmp_safety_wit_15 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (INT_MIN <= ((i * n ) + col ))) (PreH18 : (((i * n ) + col ) <= INT_MAX)) (PreH19 : (rep_vector lx n X )) (PreH20 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (mpz_array inv (n * n ) ((@replace_Znth Z) (((i * n ) + col )) (((@Znth Z) (i) (lx) (0))) (linv_cur)) )
  **  (mpz_array x n lx )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition copy_vector_to_col_gmp_safety_wit_16 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (INT_MIN <= ((i * n ) + col ))) (PreH18 : (((i * n ) + col ) <= INT_MAX)) (PreH19 : (rep_vector lx n X )) (PreH20 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (mpz_array inv (n * n ) ((@replace_Znth Z) (((i * n ) + col )) (((@Znth Z) (i) (lx) (0))) (linv_cur)) )
  **  (mpz_array x n lx )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition copy_vector_to_col_gmp_entail_wit_1 :=
(
forall (B: matrix) (X: vector) (linv: (@list Z)) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z)  (PreH1 : (x <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (x <> inv)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (0 <= (n * n ))) (PreH7 : ((n * n ) <= INT_MAX)) (PreH8 : (0 <= col)) (PreH9 : (col < n)) (PreH10 : (rep_vector lx n X )) (PreH11 : (partial_rep_matrix_cols linv n col B )),
  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv )
|--
  EX (linv_cur: (@list Z)) ,
  “ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= ((0 * n ) + col )) ”
  &&  “ (((0 * n ) + col ) < (n * n )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < n) ”
  &&  “ (INT_MIN <= ((0 * n ) + col )) ”
  &&  “ (((0 * n ) + col ) <= INT_MAX) ”
  &&  “ (rep_vector lx n X ) ”
  &&  “ (partial_rep_matrix_col_copy linv_cur n col 0 B X ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
) \/
(
forall (B: matrix) (X: vector) (linv: (@list Z)) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z)  (PreH1 : (x <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (x <> inv)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (0 <= (n * n ))) (PreH7 : ((n * n ) <= INT_MAX)) (PreH8 : (0 <= col)) (PreH9 : (col < n)) (PreH10 : (rep_vector lx n X )) (PreH11 : (partial_rep_matrix_cols linv n col B )),
  TT && emp 
|--
  “ (partial_rep_matrix_col_copy linv n col 0 B X ) ”
  &&  emp
).

Definition copy_vector_to_col_gmp_entail_wit_1_split_goal_1 :=
forall (B: matrix) (X: vector) (linv: (@list Z)) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z)  (PreH1 : (x <> 0)) (PreH2 : (inv <> 0)) (PreH3 : (x <> inv)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (0 <= (n * n ))) (PreH7 : ((n * n ) <= INT_MAX)) (PreH8 : (0 <= col)) (PreH9 : (col < n)) (PreH10 : (rep_vector lx n X )) (PreH11 : (partial_rep_matrix_cols linv n col B )),
  (partial_rep_matrix_col_copy linv n col 0 B X )
.

Definition copy_vector_to_col_gmp_entail_wit_2 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (INT_MIN <= ((i * n ) + col ))) (PreH18 : (((i * n ) + col ) <= INT_MAX)) (PreH19 : (rep_vector lx n X )) (PreH20 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (mpz_array inv (n * n ) ((@replace_Znth Z) (((i * n ) + col )) (((@Znth Z) (i) (lx) (0))) (linv_cur)) )
  **  (mpz_array x n lx )
|--
  (EX (linv_cur_2: (@list Z)) ,
  “ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * n ) + col )) ”
  &&  “ ((((i + 1 ) * n ) + col ) < (n * n )) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= (((i + 1 ) * n ) + col )) ”
  &&  “ ((((i + 1 ) * n ) + col ) <= INT_MAX) ”
  &&  “ (rep_vector lx n X ) ”
  &&  “ (partial_rep_matrix_col_copy linv_cur_2 n col (i + 1 ) B X ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur_2 ))
  ||
  (EX (linv_cur_2: (@list Z)) ,
  “ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * n ) + col )) ”
  &&  “ ((((i + 1 ) * n ) + col ) < (n * n )) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (rep_vector lx n X ) ”
  &&  “ (partial_rep_matrix_col_copy linv_cur_2 n col (i + 1 ) B X ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur_2 ))
  ||
  (EX (linv_cur_2: (@list Z)) ,
  “ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (((i + 1 ) * n ) + col )) ”
  &&  “ ((((i + 1 ) * n ) + col ) < (n * n )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (INT_MIN <= (((i + 1 ) * n ) + col )) ”
  &&  “ ((((i + 1 ) * n ) + col ) <= INT_MAX) ”
  &&  “ (rep_vector lx n X ) ”
  &&  “ (partial_rep_matrix_col_copy linv_cur_2 n col (i + 1 ) B X ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur_2 ))
  ||
  (EX (linv_cur_2: (@list Z)) ,
  “ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (INT_MIN <= (((i + 1 ) * n ) + col )) ”
  &&  “ ((((i + 1 ) * n ) + col ) <= INT_MAX) ”
  &&  “ (rep_vector lx n X ) ”
  &&  “ (partial_rep_matrix_col_copy linv_cur_2 n col (i + 1 ) B X ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur_2 ))
  ||
  (EX (linv_cur_2: (@list Z)) ,
  “ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (rep_vector lx n X ) ”
  &&  “ (partial_rep_matrix_col_copy linv_cur_2 n col (i + 1 ) B X ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur_2 ))
.

Definition copy_vector_to_col_gmp_return_wit_1 :=
(
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (i >= n)) (PreH16 : (INT_MIN <= ((i * n ) + col ))) (PreH17 : (((i * n ) + col ) <= INT_MAX)) (PreH18 : (rep_vector lx n X )) (PreH19 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  EX (linv2: (@list Z)) ,
  “ (partial_rep_matrix_cols linv2 n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv2 )
) \/
(
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (i >= n)) (PreH16 : (INT_MIN <= ((i * n ) + col ))) (PreH17 : (((i * n ) + col ) <= INT_MAX)) (PreH18 : (rep_vector lx n X )) (PreH19 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  TT && emp 
|--
  “ (partial_rep_matrix_cols linv_cur n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  emp
).

Definition copy_vector_to_col_gmp_return_wit_1_split_goal_1 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (i >= n)) (PreH16 : (INT_MIN <= ((i * n ) + col ))) (PreH17 : (((i * n ) + col ) <= INT_MAX)) (PreH18 : (rep_vector lx n X )) (PreH19 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (partial_rep_matrix_cols linv_cur n (col + 1 ) (matrix_set_col (B) (col) (X)) )
.

Definition copy_vector_to_col_gmp_return_wit_2 :=
(
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (i >= n)) (PreH16 : (i >= n)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  EX (linv2: (@list Z)) ,
  “ (partial_rep_matrix_cols linv2 n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv2 )
) \/
(
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (i >= n)) (PreH16 : (i >= n)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  TT && emp 
|--
  “ (partial_rep_matrix_cols linv_cur n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  emp
).

Definition copy_vector_to_col_gmp_return_wit_2_split_goal_1 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (i >= n)) (PreH16 : (i >= n)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (partial_rep_matrix_cols linv_cur n (col + 1 ) (matrix_set_col (B) (col) (X)) )
.

Definition copy_vector_to_col_gmp_return_wit_3 :=
(
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (i >= n)) (PreH15 : (INT_MIN <= ((i * n ) + col ))) (PreH16 : (((i * n ) + col ) <= INT_MAX)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  EX (linv2: (@list Z)) ,
  “ (partial_rep_matrix_cols linv2 n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv2 )
) \/
(
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (i >= n)) (PreH15 : (INT_MIN <= ((i * n ) + col ))) (PreH16 : (((i * n ) + col ) <= INT_MAX)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  TT && emp 
|--
  “ (partial_rep_matrix_cols linv_cur n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  emp
).

Definition copy_vector_to_col_gmp_return_wit_3_split_goal_1 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (i >= n)) (PreH15 : (INT_MIN <= ((i * n ) + col ))) (PreH16 : (((i * n ) + col ) <= INT_MAX)) (PreH17 : (rep_vector lx n X )) (PreH18 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (partial_rep_matrix_cols linv_cur n (col + 1 ) (matrix_set_col (B) (col) (X)) )
.

Definition copy_vector_to_col_gmp_return_wit_4 :=
(
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (i >= n)) (PreH15 : (i >= n)) (PreH16 : (rep_vector lx n X )) (PreH17 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  EX (linv2: (@list Z)) ,
  “ (partial_rep_matrix_cols linv2 n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv2 )
) \/
(
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (i >= n)) (PreH15 : (i >= n)) (PreH16 : (rep_vector lx n X )) (PreH17 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  TT && emp 
|--
  “ (partial_rep_matrix_cols linv_cur n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  emp
).

Definition copy_vector_to_col_gmp_return_wit_4_split_goal_1 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i >= n)) (PreH14 : (i >= n)) (PreH15 : (i >= n)) (PreH16 : (rep_vector lx n X )) (PreH17 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (partial_rep_matrix_cols linv_cur n (col + 1 ) (matrix_set_col (B) (col) (X)) )
.

Definition copy_vector_to_col_gmp_partial_solve_wit_1 :=
forall (B: matrix) (X: vector) (lx: (@list Z)) (n: Z) (x: Z) (col: Z) (inv: Z) (i: Z) (linv_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (x <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (x <> inv)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (0 <= (n * n ))) (PreH8 : ((n * n ) <= INT_MAX)) (PreH9 : (0 <= col)) (PreH10 : (col < n)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= ((i * n ) + col ))) (PreH14 : (((i * n ) + col ) < (n * n ))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (INT_MIN <= ((i * n ) + col ))) (PreH18 : (((i * n ) + col ) <= INT_MAX)) (PreH19 : (rep_vector lx n X )) (PreH20 : (partial_rep_matrix_col_copy linv_cur n col i B X )),
  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv_cur )
|--
  “ (i < n) ”
  &&  “ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ((i * n ) + col )) ”
  &&  “ (((i * n ) + col ) < (n * n )) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (INT_MIN <= ((i * n ) + col )) ”
  &&  “ (((i * n ) + col ) <= INT_MAX) ”
  &&  “ (rep_vector lx n X ) ”
  &&  “ (partial_rep_matrix_col_copy linv_cur n col i B X ) ”
  &&  (store_Z (inv + (((i * n ) + col ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * n ) + col )) (linv_cur) (0)) )
  **  (store_Z (x + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (lx) (0)) )
  **  (mpz_missing_i inv ((i * n ) + col ) 0 (n * n ) linv_cur )
  **  (mpz_missing_i x i 0 n lx )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_copy_vector_to_col_gmp_safety_wit_1 : copy_vector_to_col_gmp_safety_wit_1.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_2 : copy_vector_to_col_gmp_safety_wit_2.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_3 : copy_vector_to_col_gmp_safety_wit_3.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_4 : copy_vector_to_col_gmp_safety_wit_4.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_5 : copy_vector_to_col_gmp_safety_wit_5.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_6 : copy_vector_to_col_gmp_safety_wit_6.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_7 : copy_vector_to_col_gmp_safety_wit_7.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_8 : copy_vector_to_col_gmp_safety_wit_8.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_9 : copy_vector_to_col_gmp_safety_wit_9.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_10 : copy_vector_to_col_gmp_safety_wit_10.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_11 : copy_vector_to_col_gmp_safety_wit_11.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_12 : copy_vector_to_col_gmp_safety_wit_12.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_13 : copy_vector_to_col_gmp_safety_wit_13.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_14 : copy_vector_to_col_gmp_safety_wit_14.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_15 : copy_vector_to_col_gmp_safety_wit_15.
Axiom proof_of_copy_vector_to_col_gmp_safety_wit_16 : copy_vector_to_col_gmp_safety_wit_16.
Axiom proof_of_copy_vector_to_col_gmp_entail_wit_1 : copy_vector_to_col_gmp_entail_wit_1.
Axiom proof_of_copy_vector_to_col_gmp_entail_wit_2 : copy_vector_to_col_gmp_entail_wit_2.
Axiom proof_of_copy_vector_to_col_gmp_return_wit_1 : copy_vector_to_col_gmp_return_wit_1.
Axiom proof_of_copy_vector_to_col_gmp_return_wit_2 : copy_vector_to_col_gmp_return_wit_2.
Axiom proof_of_copy_vector_to_col_gmp_return_wit_3 : copy_vector_to_col_gmp_return_wit_3.
Axiom proof_of_copy_vector_to_col_gmp_return_wit_4 : copy_vector_to_col_gmp_return_wit_4.
Axiom proof_of_copy_vector_to_col_gmp_partial_solve_wit_1 : copy_vector_to_col_gmp_partial_solve_wit_1.

End VC_Correct.
