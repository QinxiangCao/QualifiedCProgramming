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
End Specs.

Module FnPtrSpec.
Module build_aug_basis_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "build_aug_basis_gmp" ) ) Specs.build_aug_basis_gmp.low_level_spec.
End build_aug_basis_gmp.
Module mpz_set_ui.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_set_ui" ) ) Specs.mpz_set_ui.default.
End mpz_set_ui.
Module mpz_set.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End mpz_set.
End FnPtrSpec.

(*----- Function build_aug_basis_gmp -----*)

Definition build_aug_basis_gmp_safety_wit_1 :=
forall (A: matrix) (la: (@list Z)) (laug: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z)  (PreH1 : (a <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (a <> aug)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (0 <= (n * n ))) (PreH9 : ((n * n ) <= INT_MAX)) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (0 <= col)) (PreH13 : (col < n)) (PreH14 : (rep_matrix la n n A )) (PreH15 : (mat_mod zp n n A )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_2 :=
forall (A: matrix) (la: (@list Z)) (laug: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z)  (PreH1 : (a <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (a <> aug)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (0 <= (n * n ))) (PreH9 : ((n * n ) <= INT_MAX)) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (0 <= col)) (PreH13 : (col < n)) (PreH14 : (rep_matrix la n n A )) (PreH15 : (mat_mod zp n n A )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_3 :=
forall (A: matrix) (la: (@list Z)) (laug: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z)  (PreH1 : (a <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (a <> aug)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (0 <= (n * n ))) (PreH9 : ((n * n ) <= INT_MAX)) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (0 <= col)) (PreH13 : (col < n)) (PreH14 : (rep_matrix la n n A )) (PreH15 : (mat_mod zp n n A )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_aug_basis_gmp_safety_wit_4 :=
forall (A: matrix) (la: (@list Z)) (laug: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z)  (PreH1 : (a <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (a <> aug)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (0 <= (n * n ))) (PreH9 : ((n * n ) <= INT_MAX)) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (0 <= col)) (PreH13 : (col < n)) (PreH14 : (rep_matrix la n n A )) (PreH15 : (mat_mod zp n n A )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_aug_basis_gmp_safety_wit_5 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (idx = (i * cols ))) (PreH20 : (0 <= idx)) (PreH21 : (idx <= (n * cols ))) (PreH22 : (INT_MIN <= idx)) (PreH23 : (idx <= INT_MAX)) (PreH24 : (rep_matrix la n n A )) (PreH25 : (mat_mod zp n n A )) (PreH26 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_aug_basis_gmp_safety_wit_6 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j < cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ False ”
.

Definition build_aug_basis_gmp_safety_wit_7 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j < cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ False ”
.

Definition build_aug_basis_gmp_safety_wit_8 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j <> n)) (PreH2 : (j < cols)) (PreH3 : (a <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> aug)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (0 <= (n * n ))) (PreH13 : ((n * n ) <= INT_MAX)) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j <= cols)) (PreH22 : (idx = ((i * cols ) + j ))) (PreH23 : (0 <= idx)) (PreH24 : (idx <= (n * cols ))) (PreH25 : (idx < (n * cols ))) (PreH26 : (j >= n)) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ False ”
.

Definition build_aug_basis_gmp_safety_wit_9 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_10 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_11 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_aug_basis_gmp_safety_wit_12 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_aug_basis_gmp_safety_wit_13 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j <> n)) (PreH2 : (j < cols)) (PreH3 : (a <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> aug)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (0 <= (n * n ))) (PreH13 : ((n * n ) <= INT_MAX)) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j <= cols)) (PreH22 : (idx = ((i * cols ) + j ))) (PreH23 : (0 <= idx)) (PreH24 : (idx <= (n * cols ))) (PreH25 : (idx < (n * cols ))) (PreH26 : (0 <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) < (n * n ))) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (((i * n ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * n ) + j )) ”
.

Definition build_aug_basis_gmp_safety_wit_14 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j <> n)) (PreH2 : (j < cols)) (PreH3 : (a <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> aug)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (0 <= (n * n ))) (PreH13 : ((n * n ) <= INT_MAX)) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j <= cols)) (PreH22 : (idx = ((i * cols ) + j ))) (PreH23 : (0 <= idx)) (PreH24 : (idx <= (n * cols ))) (PreH25 : (idx < (n * cols ))) (PreH26 : (0 <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) < (n * n ))) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ ((i * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * n )) ”
.

Definition build_aug_basis_gmp_safety_wit_15 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_16 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_17 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_18 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_19 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_20 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_21 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_22 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_23 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j <> n)) (PreH2 : (j < cols)) (PreH3 : (a <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> aug)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (0 <= (n * n ))) (PreH13 : ((n * n ) <= INT_MAX)) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j <= cols)) (PreH22 : (idx = ((i * cols ) + j ))) (PreH23 : (0 <= idx)) (PreH24 : (idx <= (n * cols ))) (PreH25 : (idx < (n * cols ))) (PreH26 : (0 <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) < (n * n ))) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (((@Znth Z) (((i * n ) + j )) (la) (0))) (laug_cur)) )
  **  (mpz_array a (n * n ) la )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_24 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j <> n)) (PreH2 : (j < cols)) (PreH3 : (a <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> aug)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (0 <= (n * n ))) (PreH13 : ((n * n ) <= INT_MAX)) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j <= cols)) (PreH22 : (idx = ((i * cols ) + j ))) (PreH23 : (0 <= idx)) (PreH24 : (idx <= (n * cols ))) (PreH25 : (idx < (n * cols ))) (PreH26 : (0 <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) < (n * n ))) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (((@Znth Z) (((i * n ) + j )) (la) (0))) (laug_cur)) )
  **  (mpz_array a (n * n ) la )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_25 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_26 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_27 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_28 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_29 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_30 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_31 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_32 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_33 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j <> n)) (PreH2 : (j < cols)) (PreH3 : (a <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> aug)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (0 <= (n * n ))) (PreH13 : ((n * n ) <= INT_MAX)) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j <= cols)) (PreH22 : (idx = ((i * cols ) + j ))) (PreH23 : (0 <= idx)) (PreH24 : (idx <= (n * cols ))) (PreH25 : (idx < (n * cols ))) (PreH26 : (0 <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) < (n * n ))) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (((@Znth Z) (((i * n ) + j )) (la) (0))) (laug_cur)) )
  **  (mpz_array a (n * n ) la )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
|--
  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (idx + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_34 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j <> n)) (PreH2 : (j < cols)) (PreH3 : (a <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> aug)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (0 <= (n * n ))) (PreH13 : ((n * n ) <= INT_MAX)) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j <= cols)) (PreH22 : (idx = ((i * cols ) + j ))) (PreH23 : (0 <= idx)) (PreH24 : (idx <= (n * cols ))) (PreH25 : (idx < (n * cols ))) (PreH26 : (0 <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) < (n * n ))) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (((@Znth Z) (((i * n ) + j )) (la) (0))) (laug_cur)) )
  **  (mpz_array a (n * n ) la )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_35 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_36 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_37 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_38 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_39 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_40 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_safety_wit_41 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_aug_basis_gmp_safety_wit_42 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_aug_basis_gmp_entail_wit_1 :=
(
forall (A: matrix) (la: (@list Z)) (laug: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z)  (PreH1 : (a <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (a <> aug)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (0 <= (n * n ))) (PreH9 : ((n * n ) <= INT_MAX)) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (0 <= col)) (PreH13 : (col < n)) (PreH14 : (rep_matrix la n n A )) (PreH15 : (mat_mod zp n n A )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
|--
  EX (laug_cur: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (0 * (n + 1 ) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ (INT_MIN <= 0) ”
  &&  “ (0 <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur n (n + 1 ) 0 (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug_cur )
) \/
(
forall (A: matrix) (la: (@list Z)) (laug: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z)  (PreH1 : (a <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (a <> aug)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (0 <= (n * n ))) (PreH9 : ((n * n ) <= INT_MAX)) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (0 <= col)) (PreH13 : (col < n)) (PreH14 : (rep_matrix la n n A )) (PreH15 : (mat_mod zp n n A )),
  TT && emp 
|--
  “ (partial_rep_matrix laug n (n + 1 ) 0 (matrix_aug_basis (n) (A) (col)) ) ”
  &&  emp
).

Definition build_aug_basis_gmp_entail_wit_1_split_goal_1 :=
forall (A: matrix) (la: (@list Z)) (laug: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z)  (PreH1 : (a <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (a <> aug)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (2 <= zp)) (PreH8 : (0 <= (n * n ))) (PreH9 : ((n * n ) <= INT_MAX)) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (0 <= col)) (PreH13 : (col < n)) (PreH14 : (rep_matrix la n n A )) (PreH15 : (mat_mod zp n n A )),
  (partial_rep_matrix laug n (n + 1 ) 0 (matrix_aug_basis (n) (A) (col)) )
.

Definition build_aug_basis_gmp_entail_wit_2 :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (idx = (i * cols ))) (PreH20 : (0 <= idx)) (PreH21 : (idx <= (n * cols ))) (PreH22 : (INT_MIN <= idx)) (PreH23 : (idx <= INT_MAX)) (PreH24 : (rep_matrix la n n A )) (PreH25 : (mat_mod zp n n A )) (PreH26 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= cols) ”
  &&  “ (idx = ((i * cols ) + 0 )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (idx < (n * cols )) ”
  &&  “ (0 <= ((i * n ) + 0 )) ”
  &&  “ (((i * n ) + 0 ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + 0 )) ”
  &&  “ (((i * n ) + 0 ) <= INT_MAX) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 )
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (idx = (i * cols ))) (PreH20 : (0 <= idx)) (PreH21 : (idx <= (n * cols ))) (PreH22 : (INT_MIN <= idx)) (PreH23 : (idx <= INT_MAX)) (PreH24 : (rep_matrix la n n A )) (PreH25 : (mat_mod zp n n A )) (PreH26 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  TT && emp 
|--
  “ (((i * n ) + 0 ) < (n * n )) ”
  &&  “ ((i * (n + 1 ) ) < (n * (n + 1 ) )) ”
  &&  emp
).

Definition build_aug_basis_gmp_entail_wit_2_split_goal_1 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (idx = (i * cols ))) (PreH20 : (0 <= idx)) (PreH21 : (idx <= (n * cols ))) (PreH22 : (INT_MIN <= idx)) (PreH23 : (idx <= INT_MAX)) (PreH24 : (rep_matrix la n n A )) (PreH25 : (mat_mod zp n n A )) (PreH26 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (((i * n ) + 0 ) < (n * n ))
.

Definition build_aug_basis_gmp_entail_wit_2_split_goal_2 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (idx = (i * cols ))) (PreH20 : (0 <= idx)) (PreH21 : (idx <= (n * cols ))) (PreH22 : (INT_MIN <= idx)) (PreH23 : (idx <= INT_MAX)) (PreH24 : (rep_matrix la n n A )) (PreH25 : (mat_mod zp n n A )) (PreH26 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  ((i * (n + 1 ) ) < (n * (n + 1 ) ))
.

Definition build_aug_basis_gmp_entail_wit_3_1 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ ((j + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ ((j + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ (0 <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
.

Definition build_aug_basis_gmp_entail_wit_3_2 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (1) (laug_cur)) )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ ((j + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ ((j + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ (0 <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
.

Definition build_aug_basis_gmp_entail_wit_3_3 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ ((j + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ ((j + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ (0 <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
.

Definition build_aug_basis_gmp_entail_wit_3_4 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (0) (laug_cur)) )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
|--
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ ((j + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ ((j + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ (0 <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
.

Definition build_aug_basis_gmp_entail_wit_3_5 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j <> n)) (PreH2 : (j < cols)) (PreH3 : (a <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> aug)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (0 <= (n * n ))) (PreH13 : ((n * n ) <= INT_MAX)) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j <= cols)) (PreH22 : (idx = ((i * cols ) + j ))) (PreH23 : (0 <= idx)) (PreH24 : (idx <= (n * cols ))) (PreH25 : (idx < (n * cols ))) (PreH26 : (0 <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) < (n * n ))) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (idx) (((@Znth Z) (((i * n ) + j )) (la) (0))) (laug_cur)) )
  **  (mpz_array a (n * n ) la )
  **  (store_Z p zp )
|--
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ ((j + 1 ) >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
  ||
  (EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((idx + 1 ) = ((i * cols ) + (j + 1 ) )) ”
  &&  “ (0 <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= (n * cols )) ”
  &&  “ ((idx + 1 ) < (n * cols )) ”
  &&  “ (0 <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + (j + 1 ) )) ”
  &&  “ (((i * n ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= (idx + 1 )) ”
  &&  “ ((idx + 1 ) <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols (idx + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 ))
.

Definition build_aug_basis_gmp_entail_wit_4_1 :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (idx = ((i + 1 ) * cols )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 )
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  TT && emp 
|--
  “ (((i * (n + 1 ) ) + j ) = ((i + 1 ) * (n + 1 ) )) ”
  &&  emp
).

Definition build_aug_basis_gmp_entail_wit_4_1_split_goal_1 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (((i * (n + 1 ) ) + j ) = ((i + 1 ) * (n + 1 ) ))
.

Definition build_aug_basis_gmp_entail_wit_4_2 :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (idx = ((i + 1 ) * cols )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 )
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  TT && emp 
|--
  “ (((i * (n + 1 ) ) + j ) = ((i + 1 ) * (n + 1 ) )) ”
  &&  emp
).

Definition build_aug_basis_gmp_entail_wit_4_2_split_goal_1 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (idx < (n * cols ))) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (((i * (n + 1 ) ) + j ) = ((i + 1 ) * (n + 1 ) ))
.

Definition build_aug_basis_gmp_entail_wit_4_3 :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (idx = ((i + 1 ) * cols )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 )
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  TT && emp 
|--
  “ (((i * (n + 1 ) ) + j ) = ((i + 1 ) * (n + 1 ) )) ”
  &&  emp
).

Definition build_aug_basis_gmp_entail_wit_4_3_split_goal_1 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (j >= n)) (PreH26 : (INT_MIN <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) <= INT_MAX)) (PreH28 : (INT_MIN <= idx)) (PreH29 : (idx <= INT_MAX)) (PreH30 : (rep_matrix la n n A )) (PreH31 : (mat_mod zp n n A )) (PreH32 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (((i * (n + 1 ) ) + j ) = ((i + 1 ) * (n + 1 ) ))
.

Definition build_aug_basis_gmp_entail_wit_4_4 :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  EX (laug_cur_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (idx = ((i + 1 ) * cols )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur_2 n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur_2 )
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  TT && emp 
|--
  “ (((i * (n + 1 ) ) + j ) = ((i + 1 ) * (n + 1 ) )) ”
  &&  emp
).

Definition build_aug_basis_gmp_entail_wit_4_4_split_goal_1 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j >= cols)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= cols)) (PreH21 : (idx = ((i * cols ) + j ))) (PreH22 : (0 <= idx)) (PreH23 : (idx <= (n * cols ))) (PreH24 : (j >= cols)) (PreH25 : (0 <= ((i * n ) + j ))) (PreH26 : (((i * n ) + j ) < (n * n ))) (PreH27 : (INT_MIN <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) <= INT_MAX)) (PreH29 : (INT_MIN <= idx)) (PreH30 : (idx <= INT_MAX)) (PreH31 : (rep_matrix la n n A )) (PreH32 : (mat_mod zp n n A )) (PreH33 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (((i * (n + 1 ) ) + j ) = ((i + 1 ) * (n + 1 ) ))
.

Definition build_aug_basis_gmp_return_wit_1 :=
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (idx = (i * cols ))) (PreH20 : (0 <= idx)) (PreH21 : (idx <= (n * cols ))) (PreH22 : (INT_MIN <= idx)) (PreH23 : (idx <= INT_MAX)) (PreH24 : (rep_matrix la n n A )) (PreH25 : (mat_mod zp n n A )) (PreH26 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  EX (laug2: (@list Z)) ,
  “ (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
) \/
(
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (a <> aug)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (0 <= (n * n ))) (PreH12 : ((n * n ) <= INT_MAX)) (PreH13 : (0 <= (n * cols ))) (PreH14 : ((n * cols ) <= INT_MAX)) (PreH15 : (0 <= col)) (PreH16 : (col < n)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (idx = (i * cols ))) (PreH20 : (0 <= idx)) (PreH21 : (idx <= (n * cols ))) (PreH22 : (INT_MIN <= idx)) (PreH23 : (idx <= INT_MAX)) (PreH24 : (rep_matrix la n n A )) (PreH25 : (mat_mod zp n n A )) (PreH26 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  EX (laug2: (@list Z)) ,
  “ (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
).

Definition build_aug_basis_gmp_partial_solve_wit_1 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (1 = 1) ”
  &&  “ (0 <= 1) ”
  &&  “ (i = col) ”
  &&  “ (j = n) ”
  &&  “ (j < cols) ”
  &&  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (idx = ((i * cols ) + j )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (idx < (n * cols )) ”
  &&  “ (j >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + j )) ”
  &&  “ (((i * n ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z (aug + (idx * sizeof( "__mpz_struct" ))) ((@Znth Z) (idx) (laug_cur) (0)) )
  **  (mpz_missing_i aug idx 0 (n * cols ) laug_cur )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
.

Definition build_aug_basis_gmp_partial_solve_wit_2 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i = col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (1 = 1) ”
  &&  “ (0 <= 1) ”
  &&  “ (i = col) ”
  &&  “ (j = n) ”
  &&  “ (j < cols) ”
  &&  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (idx = ((i * cols ) + j )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (idx < (n * cols )) ”
  &&  “ (0 <= ((i * n ) + j )) ”
  &&  “ (((i * n ) + j ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + j )) ”
  &&  “ (((i * n ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z (aug + (idx * sizeof( "__mpz_struct" ))) ((@Znth Z) (idx) (laug_cur) (0)) )
  **  (mpz_missing_i aug idx 0 (n * cols ) laug_cur )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
.

Definition build_aug_basis_gmp_partial_solve_wit_3 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (j >= n)) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (i <> col) ”
  &&  “ (j = n) ”
  &&  “ (j < cols) ”
  &&  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (idx = ((i * cols ) + j )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (idx < (n * cols )) ”
  &&  “ (j >= n) ”
  &&  “ (INT_MIN <= ((i * n ) + j )) ”
  &&  “ (((i * n ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z (aug + (idx * sizeof( "__mpz_struct" ))) ((@Znth Z) (idx) (laug_cur) (0)) )
  **  (mpz_missing_i aug idx 0 (n * cols ) laug_cur )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
.

Definition build_aug_basis_gmp_partial_solve_wit_4 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (i <> col)) (PreH2 : (j = n)) (PreH3 : (j < cols)) (PreH4 : (a <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (p <> 0)) (PreH7 : (a <> aug)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (cols = (n + 1 ))) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (0 <= (n * n ))) (PreH14 : ((n * n ) <= INT_MAX)) (PreH15 : (0 <= (n * cols ))) (PreH16 : ((n * cols ) <= INT_MAX)) (PreH17 : (0 <= col)) (PreH18 : (col < n)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= cols)) (PreH23 : (idx = ((i * cols ) + j ))) (PreH24 : (0 <= idx)) (PreH25 : (idx <= (n * cols ))) (PreH26 : (idx < (n * cols ))) (PreH27 : (0 <= ((i * n ) + j ))) (PreH28 : (((i * n ) + j ) < (n * n ))) (PreH29 : (INT_MIN <= ((i * n ) + j ))) (PreH30 : (((i * n ) + j ) <= INT_MAX)) (PreH31 : (INT_MIN <= idx)) (PreH32 : (idx <= INT_MAX)) (PreH33 : (rep_matrix la n n A )) (PreH34 : (mat_mod zp n n A )) (PreH35 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (i <> col) ”
  &&  “ (j = n) ”
  &&  “ (j < cols) ”
  &&  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (idx = ((i * cols ) + j )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (idx < (n * cols )) ”
  &&  “ (0 <= ((i * n ) + j )) ”
  &&  “ (((i * n ) + j ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + j )) ”
  &&  “ (((i * n ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z (aug + (idx * sizeof( "__mpz_struct" ))) ((@Znth Z) (idx) (laug_cur) (0)) )
  **  (mpz_missing_i aug idx 0 (n * cols ) laug_cur )
  **  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
.

Definition build_aug_basis_gmp_partial_solve_wit_5 :=
forall (A: matrix) (la: (@list Z)) (zp: Z) (n: Z) (p: Z) (a: Z) (col: Z) (aug: Z) (cols: Z) (i: Z) (j: Z) (idx: Z) (laug_cur: (@list Z))  (PreH1 : (j <> n)) (PreH2 : (j < cols)) (PreH3 : (a <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (p <> 0)) (PreH6 : (a <> aug)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (2 <= zp)) (PreH12 : (0 <= (n * n ))) (PreH13 : ((n * n ) <= INT_MAX)) (PreH14 : (0 <= (n * cols ))) (PreH15 : ((n * cols ) <= INT_MAX)) (PreH16 : (0 <= col)) (PreH17 : (col < n)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j <= cols)) (PreH22 : (idx = ((i * cols ) + j ))) (PreH23 : (0 <= idx)) (PreH24 : (idx <= (n * cols ))) (PreH25 : (idx < (n * cols ))) (PreH26 : (0 <= ((i * n ) + j ))) (PreH27 : (((i * n ) + j ) < (n * n ))) (PreH28 : (INT_MIN <= ((i * n ) + j ))) (PreH29 : (((i * n ) + j ) <= INT_MAX)) (PreH30 : (INT_MIN <= idx)) (PreH31 : (idx <= INT_MAX)) (PreH32 : (rep_matrix la n n A )) (PreH33 : (mat_mod zp n n A )) (PreH34 : (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) )),
  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * cols ) laug_cur )
|--
  “ (j <> n) ”
  &&  “ (j < cols) ”
  &&  “ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (idx = ((i * cols ) + j )) ”
  &&  “ (0 <= idx) ”
  &&  “ (idx <= (n * cols )) ”
  &&  “ (idx < (n * cols )) ”
  &&  “ (0 <= ((i * n ) + j )) ”
  &&  “ (((i * n ) + j ) < (n * n )) ”
  &&  “ (INT_MIN <= ((i * n ) + j )) ”
  &&  “ (((i * n ) + j ) <= INT_MAX) ”
  &&  “ (INT_MIN <= idx) ”
  &&  “ (idx <= INT_MAX) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix laug_cur n cols idx (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z (aug + (idx * sizeof( "__mpz_struct" ))) ((@Znth Z) (idx) (laug_cur) (0)) )
  **  (store_Z (a + (((i * n ) + j ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * n ) + j )) (la) (0)) )
  **  (mpz_missing_i aug idx 0 (n * cols ) laug_cur )
  **  (mpz_missing_i a ((i * n ) + j ) 0 (n * n ) la )
  **  (store_Z p zp )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_build_aug_basis_gmp_safety_wit_1 : build_aug_basis_gmp_safety_wit_1.
Axiom proof_of_build_aug_basis_gmp_safety_wit_2 : build_aug_basis_gmp_safety_wit_2.
Axiom proof_of_build_aug_basis_gmp_safety_wit_3 : build_aug_basis_gmp_safety_wit_3.
Axiom proof_of_build_aug_basis_gmp_safety_wit_4 : build_aug_basis_gmp_safety_wit_4.
Axiom proof_of_build_aug_basis_gmp_safety_wit_5 : build_aug_basis_gmp_safety_wit_5.
Axiom proof_of_build_aug_basis_gmp_safety_wit_6 : build_aug_basis_gmp_safety_wit_6.
Axiom proof_of_build_aug_basis_gmp_safety_wit_7 : build_aug_basis_gmp_safety_wit_7.
Axiom proof_of_build_aug_basis_gmp_safety_wit_8 : build_aug_basis_gmp_safety_wit_8.
Axiom proof_of_build_aug_basis_gmp_safety_wit_9 : build_aug_basis_gmp_safety_wit_9.
Axiom proof_of_build_aug_basis_gmp_safety_wit_10 : build_aug_basis_gmp_safety_wit_10.
Axiom proof_of_build_aug_basis_gmp_safety_wit_11 : build_aug_basis_gmp_safety_wit_11.
Axiom proof_of_build_aug_basis_gmp_safety_wit_12 : build_aug_basis_gmp_safety_wit_12.
Axiom proof_of_build_aug_basis_gmp_safety_wit_13 : build_aug_basis_gmp_safety_wit_13.
Axiom proof_of_build_aug_basis_gmp_safety_wit_14 : build_aug_basis_gmp_safety_wit_14.
Axiom proof_of_build_aug_basis_gmp_safety_wit_15 : build_aug_basis_gmp_safety_wit_15.
Axiom proof_of_build_aug_basis_gmp_safety_wit_16 : build_aug_basis_gmp_safety_wit_16.
Axiom proof_of_build_aug_basis_gmp_safety_wit_17 : build_aug_basis_gmp_safety_wit_17.
Axiom proof_of_build_aug_basis_gmp_safety_wit_18 : build_aug_basis_gmp_safety_wit_18.
Axiom proof_of_build_aug_basis_gmp_safety_wit_19 : build_aug_basis_gmp_safety_wit_19.
Axiom proof_of_build_aug_basis_gmp_safety_wit_20 : build_aug_basis_gmp_safety_wit_20.
Axiom proof_of_build_aug_basis_gmp_safety_wit_21 : build_aug_basis_gmp_safety_wit_21.
Axiom proof_of_build_aug_basis_gmp_safety_wit_22 : build_aug_basis_gmp_safety_wit_22.
Axiom proof_of_build_aug_basis_gmp_safety_wit_23 : build_aug_basis_gmp_safety_wit_23.
Axiom proof_of_build_aug_basis_gmp_safety_wit_24 : build_aug_basis_gmp_safety_wit_24.
Axiom proof_of_build_aug_basis_gmp_safety_wit_25 : build_aug_basis_gmp_safety_wit_25.
Axiom proof_of_build_aug_basis_gmp_safety_wit_26 : build_aug_basis_gmp_safety_wit_26.
Axiom proof_of_build_aug_basis_gmp_safety_wit_27 : build_aug_basis_gmp_safety_wit_27.
Axiom proof_of_build_aug_basis_gmp_safety_wit_28 : build_aug_basis_gmp_safety_wit_28.
Axiom proof_of_build_aug_basis_gmp_safety_wit_29 : build_aug_basis_gmp_safety_wit_29.
Axiom proof_of_build_aug_basis_gmp_safety_wit_30 : build_aug_basis_gmp_safety_wit_30.
Axiom proof_of_build_aug_basis_gmp_safety_wit_31 : build_aug_basis_gmp_safety_wit_31.
Axiom proof_of_build_aug_basis_gmp_safety_wit_32 : build_aug_basis_gmp_safety_wit_32.
Axiom proof_of_build_aug_basis_gmp_safety_wit_33 : build_aug_basis_gmp_safety_wit_33.
Axiom proof_of_build_aug_basis_gmp_safety_wit_34 : build_aug_basis_gmp_safety_wit_34.
Axiom proof_of_build_aug_basis_gmp_safety_wit_35 : build_aug_basis_gmp_safety_wit_35.
Axiom proof_of_build_aug_basis_gmp_safety_wit_36 : build_aug_basis_gmp_safety_wit_36.
Axiom proof_of_build_aug_basis_gmp_safety_wit_37 : build_aug_basis_gmp_safety_wit_37.
Axiom proof_of_build_aug_basis_gmp_safety_wit_38 : build_aug_basis_gmp_safety_wit_38.
Axiom proof_of_build_aug_basis_gmp_safety_wit_39 : build_aug_basis_gmp_safety_wit_39.
Axiom proof_of_build_aug_basis_gmp_safety_wit_40 : build_aug_basis_gmp_safety_wit_40.
Axiom proof_of_build_aug_basis_gmp_safety_wit_41 : build_aug_basis_gmp_safety_wit_41.
Axiom proof_of_build_aug_basis_gmp_safety_wit_42 : build_aug_basis_gmp_safety_wit_42.
Axiom proof_of_build_aug_basis_gmp_entail_wit_1 : build_aug_basis_gmp_entail_wit_1.
Axiom proof_of_build_aug_basis_gmp_entail_wit_2 : build_aug_basis_gmp_entail_wit_2.
Axiom proof_of_build_aug_basis_gmp_entail_wit_3_1 : build_aug_basis_gmp_entail_wit_3_1.
Axiom proof_of_build_aug_basis_gmp_entail_wit_3_2 : build_aug_basis_gmp_entail_wit_3_2.
Axiom proof_of_build_aug_basis_gmp_entail_wit_3_3 : build_aug_basis_gmp_entail_wit_3_3.
Axiom proof_of_build_aug_basis_gmp_entail_wit_3_4 : build_aug_basis_gmp_entail_wit_3_4.
Axiom proof_of_build_aug_basis_gmp_entail_wit_3_5 : build_aug_basis_gmp_entail_wit_3_5.
Axiom proof_of_build_aug_basis_gmp_entail_wit_4_1 : build_aug_basis_gmp_entail_wit_4_1.
Axiom proof_of_build_aug_basis_gmp_entail_wit_4_2 : build_aug_basis_gmp_entail_wit_4_2.
Axiom proof_of_build_aug_basis_gmp_entail_wit_4_3 : build_aug_basis_gmp_entail_wit_4_3.
Axiom proof_of_build_aug_basis_gmp_entail_wit_4_4 : build_aug_basis_gmp_entail_wit_4_4.
Axiom proof_of_build_aug_basis_gmp_return_wit_1 : build_aug_basis_gmp_return_wit_1.
Axiom proof_of_build_aug_basis_gmp_partial_solve_wit_1 : build_aug_basis_gmp_partial_solve_wit_1.
Axiom proof_of_build_aug_basis_gmp_partial_solve_wit_2 : build_aug_basis_gmp_partial_solve_wit_2.
Axiom proof_of_build_aug_basis_gmp_partial_solve_wit_3 : build_aug_basis_gmp_partial_solve_wit_3.
Axiom proof_of_build_aug_basis_gmp_partial_solve_wit_4 : build_aug_basis_gmp_partial_solve_wit_4.
Axiom proof_of_build_aug_basis_gmp_partial_solve_wit_5 : build_aug_basis_gmp_partial_solve_wit_5.

End VC_Correct.
