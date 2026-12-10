From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_lib.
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
Module test_gauss_solution_mod_gmp.
Definition default : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype :=
  fun F =>
ALL (M0: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype
  (fun '((_ as n), ((_ as p), (_ as aug))) =>
  (“ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), (_ as aug))) retval =>
(orp
  (EX (X: vector) ,
  “ (retval = 1) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l ))
  (“ (retval = 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l ))))
  F.
End test_gauss_solution_mod_gmp.
Module free_matrix_gmp.
Definition default : naive_C_Rules.Spec ([i32; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (entries: (@list Z)),
HoareFun ([i32; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rows), ((_ as cols), (_ as matrix_2))) =>
  (“ (0 <= rows) ”
  &&  “ (rows <= INT_MAX) ”
  &&  “ (0 <= cols) ”
  &&  “ (cols <= INT_MAX) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((rows * cols ) > 0) -> (matrix_2 <> 0)) ”
  &&  (mpz_array matrix_2 (rows * cols ) entries )))
  (fun '((_ as rows), ((_ as cols), (_ as matrix_2))) (_ : unit) =>
  (TT && emp ))
  F.
End free_matrix_gmp.
Module check_solution_mod_gmp.
Definition default : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype :=
  fun F =>
ALL (M0: matrix),
ALL (solution: vector),
ALL (l: (@list Z)),
ALL (solution_entries: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), (_ as x)))) =>
  (“ (p <> 0) ”
  &&  “ (0 < zp) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array x n solution_entries )))
  (fun '((_ as n), ((_ as p), ((_ as aug), (_ as x)))) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (aug_solution_mod zp n M0 solution ) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array x n solution_entries ))
  (“ (retval = 0) ”
  &&  “ ~((aug_solution_mod zp n M0 solution )) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array x n solution_entries ))))
  F.
End check_solution_mod_gmp.
Module copy_matrix_gmp.
Definition default : naive_C_Rules.Spec ([i32; i32;  * struct "__mpz_struct"],  * struct "__mpz_struct")%ctype :=
  fun F =>
ALL (source_entries: (@list Z)),
ALL (row_count: Z),
ALL (column_count: Z),
ALL (source_ptr: Z),
HoareFun ([i32; i32;  * struct "__mpz_struct"],  * struct "__mpz_struct")%ctype
  (fun '((_ as rows), ((_ as cols), (_ as source))) =>
  (“ (rows = row_count) ”
  &&  “ (cols = column_count) ”
  &&  “ (source = source_ptr) ”
  &&  “ (0 <= rows) ”
  &&  “ (rows <= INT_MAX) ”
  &&  “ (0 <= cols) ”
  &&  “ (cols <= INT_MAX) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((rows * cols ) > 0) -> (source <> 0)) ”
  &&  (mpz_array source (rows * cols ) source_entries )))
  (fun '((_ as rows), ((_ as cols), (_ as source))) retval =>
(orp
  (“ ((row_count * column_count ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  (mpz_array source_ptr (row_count * column_count ) source_entries )
  **  (mpz_array retval (row_count * column_count ) source_entries ))
  (“ ((row_count * column_count ) = 0) ”
  &&  “ (retval = 0) ”
  &&  (mpz_array source_ptr (row_count * column_count ) source_entries )
  **  (mpz_array retval (row_count * column_count ) source_entries ))))
  F.
End copy_matrix_gmp.
Module create_matrix_gmp.
Definition default : naive_C_Rules.Spec ([i32; i32],  * struct "__mpz_struct")%ctype :=
  fun F =>
ALL (row_count: Z),
ALL (column_count: Z),
HoareFun ([i32; i32],  * struct "__mpz_struct")%ctype
  (fun '((_ as rows), (_ as cols)) =>
  (“ (rows = row_count) ”
  &&  “ (cols = column_count) ”
  &&  “ (0 <= rows) ”
  &&  “ (rows <= INT_MAX) ”
  &&  “ (0 <= cols) ”
  &&  “ (cols <= INT_MAX) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  emp))
  (fun '((_ as rows), (_ as cols)) retval =>
(orp
  (EX (entries: (@list Z)) ,
  “ ((row_count * column_count ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (row_count * column_count )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (row_count * column_count ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  (mpz_array retval (row_count * column_count ) entries ))
  (EX (entries_2: (@list Z)) ,
  “ ((row_count * column_count ) = 0) ”
  &&  “ (retval = 0) ”
  &&  “ (((@Zlength Z) (entries_2)) = (row_count * column_count )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (row_count * column_count ))) -> (((@Znth Z) (index) (entries_2) (0)) = 0)) ”
  &&  (mpz_array retval (row_count * column_count ) entries_2 ))))
  F.
End create_matrix_gmp.
End Specs.

Module FnPtrSpec.
Module gauss_solve_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "gauss_solve_mod_gmp" ) ) Specs.gauss_solve_mod_gmp.low_level_spec.
End gauss_solve_mod_gmp.
Module test_gauss_solution_mod_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "test_gauss_solution_mod_gmp" ) ) Specs.test_gauss_solution_mod_gmp.default.
End test_gauss_solution_mod_gmp.
Module free_matrix_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_matrix_gmp" ) ) Specs.free_matrix_gmp.default.
End free_matrix_gmp.
Module check_solution_mod_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "check_solution_mod_gmp" ) ) Specs.check_solution_mod_gmp.default.
End check_solution_mod_gmp.
Module copy_matrix_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_matrix_gmp" ) ) Specs.copy_matrix_gmp.default.
End copy_matrix_gmp.
Module create_matrix_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_matrix_gmp" ) ) Specs.create_matrix_gmp.default.
End create_matrix_gmp.
End FnPtrSpec.

(*----- Function test_gauss_solution_mod_gmp -----*)

Definition test_gauss_solution_mod_gmp_safety_wit_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (p <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (2 <= zp)) (PreH6 : (prime zp )) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH11 : (rep_matrix l n (n + 1 ) M0 )) (PreH12 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (n = 0)) (PreH2 : (p <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : (prime zp )) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_3 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (n <> 0)) (PreH2 : (p <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : (prime zp )) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "work" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_4 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (n <> 0)) (PreH2 : (p <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : (prime zp )) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "work" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_5 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z)  (PreH1 : ((n * (n + 1 ) ) = 0)) (PreH2 : (retval = 0)) (PreH3 : (n <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix l n (n + 1 ) M0 )) (PreH15 : (mat_mod zp n (n + 1 ) M0 )),
  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ False ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_6 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z)  (PreH1 : ((n * (n + 1 ) ) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (n <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix l n (n + 1 ) M0 )) (PreH15 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "x" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_7 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z))  (PreH1 : ((n * 1 ) = 0)) (PreH2 : (retval_2 = 0)) (PreH3 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH5 : ((n * (n + 1 ) ) > 0)) (PreH6 : (retval <> 0)) (PreH7 : (n <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1 ) M0 )) (PreH19 : (mat_mod zp n (n + 1 ) M0 )),
  (mpz_array retval_2 (n * 1 ) entries )
  **  ((( &( "x" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ False ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_8 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (entries_2: (@list Z))  (PreH1 : ((n * 1 ) > 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH5 : ((n * (n + 1 ) ) > 0)) (PreH6 : (retval <> 0)) (PreH7 : (n <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1 ) M0 )) (PreH19 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "result" ) )) # Bool  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 n entries_2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_9 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH2 : (retval_3 = 0)) (PreH3 : ((n * 1 ) > 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH6 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH7 : ((n * (n + 1 ) ) > 0)) (PreH8 : (retval <> 0)) (PreH9 : (n <> 0)) (PreH10 : (p <> 0)) (PreH11 : (aug <> 0)) (PreH12 : (0 <= n)) (PreH13 : (n <= 256)) (PreH14 : (2 <= zp)) (PreH15 : (prime zp )) (PreH16 : (0 <= (n * (n + 1 ) ))) (PreH17 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH18 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH19 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH20 : (rep_matrix l n (n + 1 ) M0 )) (PreH21 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array retval_2 n lx2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_10 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH2 : (retval_3 = 1)) (PreH3 : (rep_vector lx2 n X )) (PreH4 : (gauss_success zp n M0 X )) (PreH5 : ((n * 1 ) > 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH9 : ((n * (n + 1 ) ) > 0)) (PreH10 : (retval <> 0)) (PreH11 : (n <> 0)) (PreH12 : (p <> 0)) (PreH13 : (aug <> 0)) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH21 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH22 : (rep_matrix l n (n + 1 ) M0 )) (PreH23 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array retval_2 n lx2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_11 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval_3 <> 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 0)) (PreH4 : ((n * 1 ) > 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH8 : ((n * (n + 1 ) ) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (n <> 0)) (PreH11 : (p <> 0)) (PreH12 : (aug <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1 ) M0 )) (PreH22 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array retval_2 n lx2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ False ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_12 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval_3 = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 1)) (PreH4 : (rep_vector lx2 n X )) (PreH5 : (gauss_success zp n M0 X )) (PreH6 : ((n * 1 ) > 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH10 : ((n * (n + 1 ) ) > 0)) (PreH11 : (retval <> 0)) (PreH12 : (n <> 0)) (PreH13 : (p <> 0)) (PreH14 : (aug <> 0)) (PreH15 : (0 <= n)) (PreH16 : (n <= 256)) (PreH17 : (2 <= zp)) (PreH18 : (prime zp )) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH22 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH23 : (rep_matrix l n (n + 1 ) M0 )) (PreH24 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array retval_2 n lx2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ False ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_13 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X )) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_14 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 = 0)) (PreH2 : ~((aug_solution_mod zp n M0 X ))) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_15 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (X: vector) (entries_2: (@list Z))  (PreH1 : (retval_3 = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 0)) (PreH4 : ((n * 1 ) > 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH8 : ((n * (n + 1 ) ) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (n <> 0)) (PreH11 : (p <> 0)) (PreH12 : (aug <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1 ) M0 )) (PreH22 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_16 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X )) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_17 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X )) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_18 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 0)) (PreH2 : ~((aug_solution_mod zp n M0 X ))) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_19 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 0)) (PreH2 : ~((aug_solution_mod zp n M0 X ))) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_20 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (X: vector)  (PreH1 : (retval_3 = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 0)) (PreH4 : ((n * 1 ) > 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH8 : ((n * (n + 1 ) ) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (n <> 0)) (PreH11 : (p <> 0)) (PreH12 : (aug <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1 ) M0 )) (PreH22 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition test_gauss_solution_mod_gmp_safety_wit_21 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (X: vector)  (PreH1 : (retval_3 = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 0)) (PreH4 : ((n * 1 ) > 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH8 : ((n * (n + 1 ) ) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (n <> 0)) (PreH11 : (p <> 0)) (PreH12 : (aug <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1 ) M0 )) (PreH22 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_gauss_solution_mod_gmp_return_wit_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X )) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  EX (X_2: vector) ,
  “ (retval_4 = 1) ”
  &&  “ (gauss_success zp n M0 X_2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition test_gauss_solution_mod_gmp_return_wit_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 0)) (PreH2 : ~((aug_solution_mod zp n M0 X ))) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval_4 = 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition test_gauss_solution_mod_gmp_return_wit_3 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (X: vector)  (PreH1 : (retval_3 = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 0)) (PreH4 : ((n * 1 ) > 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH8 : ((n * (n + 1 ) ) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (n <> 0)) (PreH11 : (p <> 0)) (PreH12 : (aug <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1 ) M0 )) (PreH22 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (0 = 0) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition test_gauss_solution_mod_gmp_return_wit_4 :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (n = 0)) (PreH2 : (p <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : (prime zp )) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  EX (X: vector) ,
  “ (1 = 1) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (n = 0)) (PreH2 : (p <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : (prime zp )) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  TT && emp 
|--
  EX (X: vector) ,
  “ (gauss_success zp 0 M0 X ) ”
  &&  emp
).

Definition test_gauss_solution_mod_gmp_partial_solve_wit_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z)  (PreH1 : (n <> 0)) (PreH2 : (p <> 0)) (PreH3 : (aug <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (2 <= zp)) (PreH7 : (prime zp )) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (rep_matrix l n (n + 1 ) M0 )) (PreH13 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (n = n) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (aug = aug) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((n * (n + 1 ) ) > 0) -> (aug <> 0)) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array aug (n * (n + 1 ) ) l )
  **  (store_Z p zp )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_2_pure :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z)  (PreH1 : ((n * (n + 1 ) ) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (n <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix l n (n + 1 ) M0 )) (PreH15 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "x" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : ((n * (n + 1 ) ) > 0)) (PreH4 : (retval <> 0)) (PreH5 : (n <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (rep_matrix l n (n + 1 ) M0 )) (PreH17 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "x" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
).

Definition test_gauss_solution_mod_gmp_partial_solve_wit_2_pure_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : ((n * (n + 1 ) ) > 0)) (PreH4 : (retval <> 0)) (PreH5 : (n <> 0)) (PreH6 : (p <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (2 <= zp)) (PreH11 : (prime zp )) (PreH12 : (0 <= (n * (n + 1 ) ))) (PreH13 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH14 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (rep_matrix l n (n + 1 ) M0 )) (PreH17 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "x" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_2_aux :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z)  (PreH1 : ((n * (n + 1 ) ) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (n <> 0)) (PreH4 : (p <> 0)) (PreH5 : (aug <> 0)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (2 <= zp)) (PreH9 : (prime zp )) (PreH10 : (0 <= (n * (n + 1 ) ))) (PreH11 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH12 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix l n (n + 1 ) M0 )) (PreH15 : (mat_mod zp n (n + 1 ) M0 )),
  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  (store_Z p zp )
|--
  “ (n = n) ”
  &&  “ (1 = 1) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= INT_MAX) ”
  &&  “ ((n * 1 ) <= INT_MAX) ”
  &&  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  (store_Z p zp )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_2 := test_gauss_solution_mod_gmp_partial_solve_wit_2_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_2_aux.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_3 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z))  (PreH1 : ((n * 1 ) > 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH5 : ((n * (n + 1 ) ) > 0)) (PreH6 : (retval <> 0)) (PreH7 : (n <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1 ) M0 )) (PreH19 : (mat_mod zp n (n + 1 ) M0 )),
  (mpz_array retval_2 (n * 1 ) entries )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  (store_Z p zp )
|--
  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval_2 (n * 1 ) entries )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  (store_Z p zp )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_4_pure :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (entries_2: (@list Z))  (PreH1 : ((n * 1 ) > 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH5 : ((n * (n + 1 ) ) > 0)) (PreH6 : (retval <> 0)) (PreH7 : (n <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1 ) M0 )) (PreH19 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "result" ) )) # Bool  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 n entries_2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ (((@Zlength Z) (entries_2)) = n) ”
  &&  “ (retval <> retval_2) ”
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (entries_2: (@list Z))  (PreH1 : (0 <= 1)) (PreH2 : (0 >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : ((n * 1 ) > 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH9 : ((n * (n + 1 ) ) > 0)) (PreH10 : (retval <> 0)) (PreH11 : (n <> 0)) (PreH12 : (p <> 0)) (PreH13 : (aug <> 0)) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH21 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH22 : (rep_matrix l n (n + 1 ) M0 )) (PreH23 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "result" ) )) # Bool  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 n entries_2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ (retval <> retval_2) ”
  &&  “ (((@Zlength Z) (entries_2)) = n) ”
).

Definition test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (entries_2: (@list Z))  (PreH1 : (0 <= 1)) (PreH2 : (0 >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : ((n * 1 ) > 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH9 : ((n * (n + 1 ) ) > 0)) (PreH10 : (retval <> 0)) (PreH11 : (n <> 0)) (PreH12 : (p <> 0)) (PreH13 : (aug <> 0)) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH21 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH22 : (rep_matrix l n (n + 1 ) M0 )) (PreH23 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "result" ) )) # Bool  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 n entries_2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ (retval <> retval_2) ”
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_2 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (entries_2: (@list Z))  (PreH1 : (0 <= 1)) (PreH2 : (0 >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : ((n * 1 ) > 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH8 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH9 : ((n * (n + 1 ) ) > 0)) (PreH10 : (retval <> 0)) (PreH11 : (n <> 0)) (PreH12 : (p <> 0)) (PreH13 : (aug <> 0)) (PreH14 : (0 <= n)) (PreH15 : (n <= 256)) (PreH16 : (2 <= zp)) (PreH17 : (prime zp )) (PreH18 : (0 <= (n * (n + 1 ) ))) (PreH19 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH20 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH21 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH22 : (rep_matrix l n (n + 1 ) M0 )) (PreH23 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "result" ) )) # Bool  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 n entries_2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  (store_Z p zp )
|--
  “ (((@Zlength Z) (entries_2)) = n) ”
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_4_aux :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (entries_2: (@list Z))  (PreH1 : ((n * 1 ) > 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH4 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH5 : ((n * (n + 1 ) ) > 0)) (PreH6 : (retval <> 0)) (PreH7 : (n <> 0)) (PreH8 : (p <> 0)) (PreH9 : (aug <> 0)) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (2 <= zp)) (PreH13 : (prime zp )) (PreH14 : (0 <= (n * (n + 1 ) ))) (PreH15 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH16 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH17 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH18 : (rep_matrix l n (n + 1 ) M0 )) (PreH19 : (mat_mod zp n (n + 1 ) M0 )),
  (mpz_array retval_2 n entries_2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  (store_Z p zp )
|--
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (retval <> retval_2) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (entries_2)) = n) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l )
  **  (mpz_array retval_2 n entries_2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_4 := test_gauss_solution_mod_gmp_partial_solve_wit_4_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_4_aux.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_5 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval_3 <> 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 1)) (PreH4 : (rep_vector lx2 n X )) (PreH5 : (gauss_success zp n M0 X )) (PreH6 : ((n * 1 ) > 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH9 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH10 : ((n * (n + 1 ) ) > 0)) (PreH11 : (retval <> 0)) (PreH12 : (n <> 0)) (PreH13 : (p <> 0)) (PreH14 : (aug <> 0)) (PreH15 : (0 <= n)) (PreH16 : (n <= 256)) (PreH17 : (2 <= zp)) (PreH18 : (prime zp )) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH22 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH23 : (rep_matrix l n (n + 1 ) M0 )) (PreH24 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array retval_2 n lx2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (p <> 0) ”
  &&  “ (0 < zp) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (retval_2 <> 0)) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval_2 n lx2 )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_6 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector)  (PreH1 : (retval_3 = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 0)) (PreH4 : ((n * 1 ) > 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH8 : ((n * (n + 1 ) ) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (n <> 0)) (PreH11 : (p <> 0)) (PreH12 : (aug <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1 ) M0 )) (PreH22 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array retval_2 n lx2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval_3 = 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 0) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval_2 n lx2 )
  **  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_7 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 0)) (PreH2 : ~((aug_solution_mod zp n M0 X ))) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval_2 n lx2 )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
|--
  “ (retval_4 = 0) ”
  &&  “ ~((aug_solution_mod zp n M0 X )) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval_2 n lx2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_8 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X )) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval_2 n lx2 )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
|--
  “ (retval_4 = 1) ”
  &&  “ (aug_solution_mod zp n M0 X ) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval_2 n lx2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_9_pure :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X )) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = 1)) (PreH6 : (aug_solution_mod zp n M0 X )) (PreH7 : (rep_matrix l n (n + 1 ) M0 )) (PreH8 : (mat_mod zp n (n + 1 ) M0 )) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (retval_3 <> 0)) (PreH11 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X )) (PreH14 : (gauss_success zp n M0 X )) (PreH15 : ((n * 1 ) > 0)) (PreH16 : (retval_2 <> 0)) (PreH17 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH18 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH19 : ((n * (n + 1 ) ) > 0)) (PreH20 : (retval <> 0)) (PreH21 : (n <> 0)) (PreH22 : (p <> 0)) (PreH23 : (aug <> 0)) (PreH24 : (0 <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : (prime zp )) (PreH28 : (0 <= (n * (n + 1 ) ))) (PreH29 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH30 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1 ) M0 )) (PreH33 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
).

Definition test_gauss_solution_mod_gmp_partial_solve_wit_9_pure_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = 1)) (PreH6 : (aug_solution_mod zp n M0 X )) (PreH7 : (rep_matrix l n (n + 1 ) M0 )) (PreH8 : (mat_mod zp n (n + 1 ) M0 )) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (retval_3 <> 0)) (PreH11 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X )) (PreH14 : (gauss_success zp n M0 X )) (PreH15 : ((n * 1 ) > 0)) (PreH16 : (retval_2 <> 0)) (PreH17 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH18 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH19 : ((n * (n + 1 ) ) > 0)) (PreH20 : (retval <> 0)) (PreH21 : (n <> 0)) (PreH22 : (p <> 0)) (PreH23 : (aug <> 0)) (PreH24 : (0 <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : (prime zp )) (PreH28 : (0 <= (n * (n + 1 ) ))) (PreH29 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH30 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1 ) M0 )) (PreH33 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_9_aux :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X )) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= INT_MAX) ”
  &&  “ ((n * 1 ) <= INT_MAX) ”
  &&  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((n * 1 ) > 0) -> (retval_2 <> 0)) ”
  &&  “ (retval_4 = 1) ”
  &&  “ (aug_solution_mod zp n M0 X ) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_9 := test_gauss_solution_mod_gmp_partial_solve_wit_9_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_9_aux.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_10_pure :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 = 0)) (PreH2 : ~((aug_solution_mod zp n M0 X ))) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = 0)) (PreH6 : ~((aug_solution_mod zp n M0 X ))) (PreH7 : (rep_matrix l n (n + 1 ) M0 )) (PreH8 : (mat_mod zp n (n + 1 ) M0 )) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (retval_3 <> 0)) (PreH11 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X )) (PreH14 : (gauss_success zp n M0 X )) (PreH15 : ((n * 1 ) > 0)) (PreH16 : (retval_2 <> 0)) (PreH17 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH18 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH19 : ((n * (n + 1 ) ) > 0)) (PreH20 : (retval <> 0)) (PreH21 : (n <> 0)) (PreH22 : (p <> 0)) (PreH23 : (aug <> 0)) (PreH24 : (0 <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : (prime zp )) (PreH28 : (0 <= (n * (n + 1 ) ))) (PreH29 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH30 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1 ) M0 )) (PreH33 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
).

Definition test_gauss_solution_mod_gmp_partial_solve_wit_10_pure_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 <= 1)) (PreH2 : (retval_4 >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_4 = 0)) (PreH6 : ~((aug_solution_mod zp n M0 X ))) (PreH7 : (rep_matrix l n (n + 1 ) M0 )) (PreH8 : (mat_mod zp n (n + 1 ) M0 )) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (retval_3 <> 0)) (PreH11 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH12 : (retval_3 = 1)) (PreH13 : (rep_vector lx2 n X )) (PreH14 : (gauss_success zp n M0 X )) (PreH15 : ((n * 1 ) > 0)) (PreH16 : (retval_2 <> 0)) (PreH17 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH18 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH19 : ((n * (n + 1 ) ) > 0)) (PreH20 : (retval <> 0)) (PreH21 : (n <> 0)) (PreH22 : (p <> 0)) (PreH23 : (aug <> 0)) (PreH24 : (0 <= n)) (PreH25 : (n <= 256)) (PreH26 : (2 <= zp)) (PreH27 : (prime zp )) (PreH28 : (0 <= (n * (n + 1 ) ))) (PreH29 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH30 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH31 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH32 : (rep_matrix l n (n + 1 ) M0 )) (PreH33 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> retval_4)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_10_aux :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z) (entries_2: (@list Z))  (PreH1 : (retval_4 = 0)) (PreH2 : ~((aug_solution_mod zp n M0 X ))) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= INT_MAX) ”
  &&  “ ((n * 1 ) <= INT_MAX) ”
  &&  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((n * 1 ) > 0) -> (retval_2 <> 0)) ”
  &&  “ (retval_4 = 0) ”
  &&  “ ~((aug_solution_mod zp n M0 X )) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_10 := test_gauss_solution_mod_gmp_partial_solve_wit_10_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_10_aux.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_11_pure :=
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (X: vector) (entries_2: (@list Z))  (PreH1 : (retval_3 = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 0)) (PreH4 : ((n * 1 ) > 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH8 : ((n * (n + 1 ) ) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (n <> 0)) (PreH11 : (p <> 0)) (PreH12 : (aug <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1 ) M0 )) (PreH22 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
) \/
(
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (X: vector) (entries_2: (@list Z))  (PreH1 : (0 <= 1)) (PreH2 : (0 >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_3 = 0)) (PreH6 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH7 : (retval_3 = 0)) (PreH8 : ((n * 1 ) > 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH11 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH12 : ((n * (n + 1 ) ) > 0)) (PreH13 : (retval <> 0)) (PreH14 : (n <> 0)) (PreH15 : (p <> 0)) (PreH16 : (aug <> 0)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * (n + 1 ) ))) (PreH22 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH23 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH24 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH25 : (rep_matrix l n (n + 1 ) M0 )) (PreH26 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
).

Definition test_gauss_solution_mod_gmp_partial_solve_wit_11_pure_split_goal_1 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (X: vector) (entries_2: (@list Z))  (PreH1 : (0 <= 1)) (PreH2 : (0 >= 0)) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (retval_3 = 0)) (PreH6 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH7 : (retval_3 = 0)) (PreH8 : ((n * 1 ) > 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH11 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH12 : ((n * (n + 1 ) ) > 0)) (PreH13 : (retval <> 0)) (PreH14 : (n <> 0)) (PreH15 : (p <> 0)) (PreH16 : (aug <> 0)) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (2 <= zp)) (PreH20 : (prime zp )) (PreH21 : (0 <= (n * (n + 1 ) ))) (PreH22 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH23 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH24 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH25 : (rep_matrix l n (n + 1 ) M0 )) (PreH26 : (mat_mod zp n (n + 1 ) M0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Ptr  |-> retval_2)
  **  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
|--
  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_11_aux :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (X: vector) (entries_2: (@list Z))  (PreH1 : (retval_3 = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 0)) (PreH4 : ((n * 1 ) > 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH8 : ((n * (n + 1 ) ) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (n <> 0)) (PreH11 : (p <> 0)) (PreH12 : (aug <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1 ) M0 )) (PreH22 : (mat_mod zp n (n + 1 ) M0 )),
  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= INT_MAX) ”
  &&  “ ((n * 1 ) <= INT_MAX) ”
  &&  “ (((n * 1 ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((n * 1 ) > 0) -> (retval_2 <> 0)) ”
  &&  “ (retval_3 = 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 0) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval_2 (n * 1 ) entries_2 )
  **  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_11 := test_gauss_solution_mod_gmp_partial_solve_wit_11_pure -> test_gauss_solution_mod_gmp_partial_solve_wit_11_aux.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_12 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 1)) (PreH2 : (aug_solution_mod zp n M0 X )) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((n * (n + 1 ) ) > 0) -> (retval <> 0)) ”
  &&  “ (retval_4 = 1) ”
  &&  “ (aug_solution_mod zp n M0 X ) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_13 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (lx2: (@list Z)) (X: vector) (retval_4: Z)  (PreH1 : (retval_4 = 0)) (PreH2 : ~((aug_solution_mod zp n M0 X ))) (PreH3 : (rep_matrix l n (n + 1 ) M0 )) (PreH4 : (mat_mod zp n (n + 1 ) M0 )) (PreH5 : (rep_vector lx2 n X )) (PreH6 : (retval_3 <> 0)) (PreH7 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH8 : (retval_3 = 1)) (PreH9 : (rep_vector lx2 n X )) (PreH10 : (gauss_success zp n M0 X )) (PreH11 : ((n * 1 ) > 0)) (PreH12 : (retval_2 <> 0)) (PreH13 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH14 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH15 : ((n * (n + 1 ) ) > 0)) (PreH16 : (retval <> 0)) (PreH17 : (n <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (0 <= n)) (PreH21 : (n <= 256)) (PreH22 : (2 <= zp)) (PreH23 : (prime zp )) (PreH24 : (0 <= (n * (n + 1 ) ))) (PreH25 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH26 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH27 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix l n (n + 1 ) M0 )) (PreH29 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((n * (n + 1 ) ) > 0) -> (retval <> 0)) ”
  &&  “ (retval_4 = 0) ”
  &&  “ ~((aug_solution_mod zp n M0 X )) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 1) ”
  &&  “ (rep_vector lx2 n X ) ”
  &&  “ (gauss_success zp n M0 X ) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition test_gauss_solution_mod_gmp_partial_solve_wit_14 :=
forall (M0: matrix) (l: (@list Z)) (zp: Z) (n: Z) (p: Z) (aug: Z) (retval: Z) (retval_2: Z) (entries: (@list Z)) (retval_3: Z) (M2: matrix) (l2: (@list Z)) (X: vector)  (PreH1 : (retval_3 = 0)) (PreH2 : (rep_matrix l2 n (n + 1 ) M2 )) (PreH3 : (retval_3 = 0)) (PreH4 : ((n * 1 ) > 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (((@Zlength Z) (entries)) = (n * 1 ))) (PreH7 : forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0))) (PreH8 : ((n * (n + 1 ) ) > 0)) (PreH9 : (retval <> 0)) (PreH10 : (n <> 0)) (PreH11 : (p <> 0)) (PreH12 : (aug <> 0)) (PreH13 : (0 <= n)) (PreH14 : (n <= 256)) (PreH15 : (2 <= zp)) (PreH16 : (prime zp )) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH21 : (rep_matrix l n (n + 1 ) M0 )) (PreH22 : (mat_mod zp n (n + 1 ) M0 )),
  (store_Z p zp )
  **  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((n * (n + 1 ) ) > 0) -> (retval <> 0)) ”
  &&  “ (retval_3 = 0) ”
  &&  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (retval_3 = 0) ”
  &&  “ ((n * 1 ) > 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (((@Zlength Z) (entries)) = (n * 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (n * 1 ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (n <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (mpz_array retval (n * (n + 1 ) ) l2 )
  **  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition test_gauss_solution_mod_gmp_which_implies_wit_1 :=
(
forall (M0: matrix) (entries: (@list Z)) (n: Z) (x: Z) ,
  (mpz_array x (n * 1 ) entries )
|--
  EX (entries_2: (@list Z)) ,
  (mpz_array x n entries_2 )
) \/
(
forall (M0: matrix) (entries: (@list Z)) (n: Z) (x: Z) ,
  (mpz_array x (n * 1 ) entries )
|--
  EX (entries_2: (@list Z)) ,
  (mpz_array x n entries_2 )
).

Definition test_gauss_solution_mod_gmp_which_implies_wit_2 :=
(
forall (M0: matrix) (entries: (@list Z)) (n: Z) (x: Z) ,
  (mpz_array x n entries )
|--
  EX (entries_2: (@list Z)) ,
  (mpz_array x (n * 1 ) entries_2 )
) \/
(
forall (M0: matrix) (entries: (@list Z)) (n: Z) (x: Z) ,
  (mpz_array x n entries )
|--
  EX (entries_2: (@list Z)) ,
  (mpz_array x (n * 1 ) entries_2 )
).

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_1 : test_gauss_solution_mod_gmp_safety_wit_1.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_2 : test_gauss_solution_mod_gmp_safety_wit_2.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_3 : test_gauss_solution_mod_gmp_safety_wit_3.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_4 : test_gauss_solution_mod_gmp_safety_wit_4.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_5 : test_gauss_solution_mod_gmp_safety_wit_5.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_6 : test_gauss_solution_mod_gmp_safety_wit_6.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_7 : test_gauss_solution_mod_gmp_safety_wit_7.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_8 : test_gauss_solution_mod_gmp_safety_wit_8.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_9 : test_gauss_solution_mod_gmp_safety_wit_9.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_10 : test_gauss_solution_mod_gmp_safety_wit_10.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_11 : test_gauss_solution_mod_gmp_safety_wit_11.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_12 : test_gauss_solution_mod_gmp_safety_wit_12.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_13 : test_gauss_solution_mod_gmp_safety_wit_13.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_14 : test_gauss_solution_mod_gmp_safety_wit_14.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_15 : test_gauss_solution_mod_gmp_safety_wit_15.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_16 : test_gauss_solution_mod_gmp_safety_wit_16.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_17 : test_gauss_solution_mod_gmp_safety_wit_17.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_18 : test_gauss_solution_mod_gmp_safety_wit_18.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_19 : test_gauss_solution_mod_gmp_safety_wit_19.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_20 : test_gauss_solution_mod_gmp_safety_wit_20.
Axiom proof_of_test_gauss_solution_mod_gmp_safety_wit_21 : test_gauss_solution_mod_gmp_safety_wit_21.
Axiom proof_of_test_gauss_solution_mod_gmp_return_wit_1 : test_gauss_solution_mod_gmp_return_wit_1.
Axiom proof_of_test_gauss_solution_mod_gmp_return_wit_2 : test_gauss_solution_mod_gmp_return_wit_2.
Axiom proof_of_test_gauss_solution_mod_gmp_return_wit_3 : test_gauss_solution_mod_gmp_return_wit_3.
Axiom proof_of_test_gauss_solution_mod_gmp_return_wit_4 : test_gauss_solution_mod_gmp_return_wit_4.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_1 : test_gauss_solution_mod_gmp_partial_solve_wit_1.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure : test_gauss_solution_mod_gmp_partial_solve_wit_2_pure.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_2 : test_gauss_solution_mod_gmp_partial_solve_wit_2.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_3 : test_gauss_solution_mod_gmp_partial_solve_wit_3.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure : test_gauss_solution_mod_gmp_partial_solve_wit_4_pure.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4 : test_gauss_solution_mod_gmp_partial_solve_wit_4.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_5 : test_gauss_solution_mod_gmp_partial_solve_wit_5.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_6 : test_gauss_solution_mod_gmp_partial_solve_wit_6.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_7 : test_gauss_solution_mod_gmp_partial_solve_wit_7.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_8 : test_gauss_solution_mod_gmp_partial_solve_wit_8.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure : test_gauss_solution_mod_gmp_partial_solve_wit_9_pure.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_9 : test_gauss_solution_mod_gmp_partial_solve_wit_9.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure : test_gauss_solution_mod_gmp_partial_solve_wit_10_pure.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_10 : test_gauss_solution_mod_gmp_partial_solve_wit_10.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure : test_gauss_solution_mod_gmp_partial_solve_wit_11_pure.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_11 : test_gauss_solution_mod_gmp_partial_solve_wit_11.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_12 : test_gauss_solution_mod_gmp_partial_solve_wit_12.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_13 : test_gauss_solution_mod_gmp_partial_solve_wit_13.
Axiom proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_14 : test_gauss_solution_mod_gmp_partial_solve_wit_14.
Axiom proof_of_test_gauss_solution_mod_gmp_which_implies_wit_1 : test_gauss_solution_mod_gmp_which_implies_wit_1.
Axiom proof_of_test_gauss_solution_mod_gmp_which_implies_wit_2 : test_gauss_solution_mod_gmp_which_implies_wit_2.

End VC_Correct.
