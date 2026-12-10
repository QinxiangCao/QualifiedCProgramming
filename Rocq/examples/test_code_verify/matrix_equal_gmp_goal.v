From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.matrix_equal_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.

Module Specs.
Module mpz_cmp.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (zl: Z),
ALL (zr: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as left), (_ as right)) =>
  ((store_Z left zl )
  **  (store_Z right zr )))
  (fun '((_ as left), (_ as right)) retval =>
(orp
  (“ (zl > zr) ”
  &&  “ (retval > 0) ”
  &&  (store_Z left zl )
  **  (store_Z right zr ))
(orp
  (“ (zl = zr) ”
  &&  “ (retval = 0) ”
  &&  (store_Z left zl )
  **  (store_Z right zr ))
  (“ (zl < zr) ”
  &&  “ (retval < 0) ”
  &&  (store_Z left zl )
  **  (store_Z right zr )))))
  F.
End mpz_cmp.
Module matrix_equal_gmp.
Definition default : naive_C_Rules.Spec ([i32; i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype :=
  fun F =>
ALL (left_entries: (@list Z)),
ALL (right_entries: (@list Z)),
ALL (left_matrix: matrix),
ALL (right_matrix: matrix),
HoareFun ([i32; i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype
  (fun '((_ as rows), ((_ as cols), ((_ as left), (_ as right)))) =>
  (“ (0 <= rows) ”
  &&  “ (rows <= INT_MAX) ”
  &&  “ (0 <= cols) ”
  &&  “ (cols <= INT_MAX) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((rows * cols ) > 0) -> (left <> 0)) ”
  &&  “ (((rows * cols ) > 0) -> (right <> 0)) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )))
  (fun '((_ as rows), ((_ as cols), ((_ as left), (_ as right)))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((matrix_eq_on rows cols left_matrix right_matrix )) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries ))
  (“ (retval = 1) ”
  &&  “ (matrix_eq_on rows cols left_matrix right_matrix ) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries ))))
  F.
End matrix_equal_gmp.
End Specs.

Module FnPtrSpec.
Module mpz_cmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_cmp" ) ) Specs.mpz_cmp.default.
End mpz_cmp.
Module matrix_equal_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "matrix_equal_gmp" ) ) Specs.matrix_equal_gmp.default.
End matrix_equal_gmp.
End FnPtrSpec.

(*----- Function matrix_equal_gmp -----*)

Definition matrix_equal_gmp_safety_wit_1 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z)  (PreH1 : (0 <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : (0 <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols ) <= INT_MAX)) (PreH6 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH7 : (((rows * cols ) > 0) -> (left <> 0))) (PreH8 : (((rows * cols ) > 0) -> (right <> 0))) (PreH9 : (rep_matrix left_entries rows cols left_matrix )) (PreH10 : (rep_matrix right_entries rows cols right_matrix )),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition matrix_equal_gmp_safety_wit_2 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z)  (PreH1 : (0 <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : (0 <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols ) <= INT_MAX)) (PreH6 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH7 : (((rows * cols ) > 0) -> (left <> 0))) (PreH8 : (((rows * cols ) > 0) -> (right <> 0))) (PreH9 : (rep_matrix left_entries rows cols left_matrix )) (PreH10 : (rep_matrix right_entries rows cols right_matrix )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matrix_equal_gmp_safety_wit_3 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (((@Znth Z) (i) (left_entries) (0)) > ((@Znth Z) (i) (right_entries) (0)))) (PreH2 : (retval > 0)) (PreH3 : (i < count)) (PreH4 : (count = (rows * cols ))) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (count <= INT_MAX)) (PreH8 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((count > 0) -> (left <> 0))) (PreH10 : ((count > 0) -> (right <> 0))) (PreH11 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH12 : (rep_matrix left_entries rows cols left_matrix )) (PreH13 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matrix_equal_gmp_safety_wit_4 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (((@Znth Z) (i) (left_entries) (0)) = ((@Znth Z) (i) (right_entries) (0)))) (PreH2 : (retval = 0)) (PreH3 : (i < count)) (PreH4 : (count = (rows * cols ))) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (count <= INT_MAX)) (PreH8 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((count > 0) -> (left <> 0))) (PreH10 : ((count > 0) -> (right <> 0))) (PreH11 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH12 : (rep_matrix left_entries rows cols left_matrix )) (PreH13 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matrix_equal_gmp_safety_wit_5 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (((@Znth Z) (i) (left_entries) (0)) < ((@Znth Z) (i) (right_entries) (0)))) (PreH2 : (retval < 0)) (PreH3 : (i < count)) (PreH4 : (count = (rows * cols ))) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (count <= INT_MAX)) (PreH8 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((count > 0) -> (left <> 0))) (PreH10 : ((count > 0) -> (right <> 0))) (PreH11 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH12 : (rep_matrix left_entries rows cols left_matrix )) (PreH13 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matrix_equal_gmp_safety_wit_6 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) > ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval > 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition matrix_equal_gmp_safety_wit_7 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) = ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition matrix_equal_gmp_safety_wit_8 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) < ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval < 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition matrix_equal_gmp_safety_wit_9 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) > ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval > 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matrix_equal_gmp_safety_wit_10 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) < ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval < 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matrix_equal_gmp_safety_wit_11 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) = ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition matrix_equal_gmp_safety_wit_12 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) = ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition matrix_equal_gmp_safety_wit_13 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols ))) (PreH3 : (0 <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH7 : ((count > 0) -> (left <> 0))) (PreH8 : ((count > 0) -> (right <> 0))) (PreH9 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix )) (PreH11 : (rep_matrix right_entries rows cols right_matrix )),
  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition matrix_equal_gmp_entail_wit_1 :=
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z)  (PreH1 : (0 <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : (0 <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols ) <= INT_MAX)) (PreH6 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH7 : (((rows * cols ) > 0) -> (left <> 0))) (PreH8 : (((rows * cols ) > 0) -> (right <> 0))) (PreH9 : (rep_matrix left_entries rows cols left_matrix )) (PreH10 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
|--
  “ ((rows * cols ) = (rows * cols )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (rows * cols )) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((rows * cols ) > 0) -> (left <> 0)) ”
  &&  “ (((rows * cols ) > 0) -> (right <> 0)) ”
  &&  “ (((@sublist Z) (0) (0) (left_entries)) = ((@sublist Z) (0) (0) (right_entries))) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
) \/
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z)  (PreH1 : (0 <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : (0 <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols ) <= INT_MAX)) (PreH6 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH7 : (((rows * cols ) > 0) -> (left <> 0))) (PreH8 : (((rows * cols ) > 0) -> (right <> 0))) (PreH9 : (rep_matrix left_entries rows cols left_matrix )) (PreH10 : (rep_matrix right_entries rows cols right_matrix )),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (left_entries)) = ((@sublist Z) (0) (0) (right_entries))) ”
  &&  emp
).

Definition matrix_equal_gmp_entail_wit_1_split_goal_1 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z)  (PreH1 : (0 <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : (0 <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols ) <= INT_MAX)) (PreH6 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH7 : (((rows * cols ) > 0) -> (left <> 0))) (PreH8 : (((rows * cols ) > 0) -> (right <> 0))) (PreH9 : (rep_matrix left_entries rows cols left_matrix )) (PreH10 : (rep_matrix right_entries rows cols right_matrix )),
  (((@sublist Z) (0) (0) (left_entries)) = ((@sublist Z) (0) (0) (right_entries)))
.

Definition matrix_equal_gmp_entail_wit_2 :=
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) = ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ (count = (rows * cols )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ ((count * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((count > 0) -> (left <> 0)) ”
  &&  “ ((count > 0) -> (right <> 0)) ”
  &&  “ (((@sublist Z) (0) ((i + 1 )) (left_entries)) = ((@sublist Z) (0) ((i + 1 )) (right_entries))) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
) \/
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) = ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  TT && emp 
|--
  “ (((@sublist Z) (0) ((i + 1 )) (left_entries)) = ((@sublist Z) (0) ((i + 1 )) (right_entries))) ”
  &&  emp
).

Definition matrix_equal_gmp_entail_wit_2_split_goal_1 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) = ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (((@sublist Z) (0) ((i + 1 )) (left_entries)) = ((@sublist Z) (0) ((i + 1 )) (right_entries)))
.

Definition matrix_equal_gmp_return_wit_1 :=
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols ))) (PreH3 : (0 <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH7 : ((count > 0) -> (left <> 0))) (PreH8 : ((count > 0) -> (right <> 0))) (PreH9 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix )) (PreH11 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ (1 = 1) ”
  &&  “ (matrix_eq_on rows cols left_matrix right_matrix ) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
) \/
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols ))) (PreH3 : (0 <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH7 : ((count > 0) -> (left <> 0))) (PreH8 : ((count > 0) -> (right <> 0))) (PreH9 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix )) (PreH11 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ (matrix_eq_on rows cols left_matrix right_matrix ) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
).

Definition matrix_equal_gmp_return_wit_1_split_goal_1 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols ))) (PreH3 : (0 <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH7 : ((count > 0) -> (left <> 0))) (PreH8 : ((count > 0) -> (right <> 0))) (PreH9 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix )) (PreH11 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ (matrix_eq_on rows cols left_matrix right_matrix ) ”
.

Definition matrix_equal_gmp_return_wit_1_split_goal_spatial :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols ))) (PreH3 : (0 <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH7 : ((count > 0) -> (left <> 0))) (PreH8 : ((count > 0) -> (right <> 0))) (PreH9 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix )) (PreH11 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
.

Definition matrix_equal_gmp_return_wit_2 :=
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) < ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval < 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ (0 = 0) ”
  &&  “ ~((matrix_eq_on rows cols left_matrix right_matrix )) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
) \/
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) < ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval < 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ ~((matrix_eq_on rows cols left_matrix right_matrix )) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
).

Definition matrix_equal_gmp_return_wit_2_split_goal_1 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) < ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval < 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ ~((matrix_eq_on rows cols left_matrix right_matrix )) ”
.

Definition matrix_equal_gmp_return_wit_2_split_goal_spatial :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) < ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval < 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
.

Definition matrix_equal_gmp_return_wit_3 :=
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) > ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval > 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ (0 = 0) ”
  &&  “ ~((matrix_eq_on rows cols left_matrix right_matrix )) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
) \/
(
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) > ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval > 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ ~((matrix_eq_on rows cols left_matrix right_matrix )) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
).

Definition matrix_equal_gmp_return_wit_3_split_goal_1 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) > ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval > 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ ~((matrix_eq_on rows cols left_matrix right_matrix )) ”
.

Definition matrix_equal_gmp_return_wit_3_split_goal_spatial :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (((@Znth Z) (i) (left_entries) (0)) > ((@Znth Z) (i) (right_entries) (0)))) (PreH3 : (retval > 0)) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols ))) (PreH6 : (0 <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((count > 0) -> (left <> 0))) (PreH11 : ((count > 0) -> (right <> 0))) (PreH12 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix )) (PreH14 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )
.

Definition matrix_equal_gmp_partial_solve_wit_1 :=
forall (left_entries: (@list Z)) (right_entries: (@list Z)) (left_matrix: matrix) (right_matrix: matrix) (rows: Z) (cols: Z) (left: Z) (right: Z) (count: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (count = (rows * cols ))) (PreH3 : (0 <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH7 : ((count > 0) -> (left <> 0))) (PreH8 : ((count > 0) -> (right <> 0))) (PreH9 : (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix )) (PreH11 : (rep_matrix right_entries rows cols right_matrix )),
  (mpz_array left count left_entries )
  **  (mpz_array right count right_entries )
|--
  “ (i < count) ”
  &&  “ (count = (rows * cols )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ ((count * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((count > 0) -> (left <> 0)) ”
  &&  “ ((count > 0) -> (right <> 0)) ”
  &&  “ (((@sublist Z) (0) (i) (left_entries)) = ((@sublist Z) (0) (i) (right_entries))) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (store_Z (left + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (left_entries) (0)) )
  **  (store_Z (right + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (right_entries) (0)) )
  **  (mpz_missing_i right i 0 count right_entries )
  **  (mpz_missing_i left i 0 count left_entries )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_matrix_equal_gmp_safety_wit_1 : matrix_equal_gmp_safety_wit_1.
Axiom proof_of_matrix_equal_gmp_safety_wit_2 : matrix_equal_gmp_safety_wit_2.
Axiom proof_of_matrix_equal_gmp_safety_wit_3 : matrix_equal_gmp_safety_wit_3.
Axiom proof_of_matrix_equal_gmp_safety_wit_4 : matrix_equal_gmp_safety_wit_4.
Axiom proof_of_matrix_equal_gmp_safety_wit_5 : matrix_equal_gmp_safety_wit_5.
Axiom proof_of_matrix_equal_gmp_safety_wit_6 : matrix_equal_gmp_safety_wit_6.
Axiom proof_of_matrix_equal_gmp_safety_wit_7 : matrix_equal_gmp_safety_wit_7.
Axiom proof_of_matrix_equal_gmp_safety_wit_8 : matrix_equal_gmp_safety_wit_8.
Axiom proof_of_matrix_equal_gmp_safety_wit_9 : matrix_equal_gmp_safety_wit_9.
Axiom proof_of_matrix_equal_gmp_safety_wit_10 : matrix_equal_gmp_safety_wit_10.
Axiom proof_of_matrix_equal_gmp_safety_wit_11 : matrix_equal_gmp_safety_wit_11.
Axiom proof_of_matrix_equal_gmp_safety_wit_12 : matrix_equal_gmp_safety_wit_12.
Axiom proof_of_matrix_equal_gmp_safety_wit_13 : matrix_equal_gmp_safety_wit_13.
Axiom proof_of_matrix_equal_gmp_entail_wit_1 : matrix_equal_gmp_entail_wit_1.
Axiom proof_of_matrix_equal_gmp_entail_wit_2 : matrix_equal_gmp_entail_wit_2.
Axiom proof_of_matrix_equal_gmp_return_wit_1 : matrix_equal_gmp_return_wit_1.
Axiom proof_of_matrix_equal_gmp_return_wit_2 : matrix_equal_gmp_return_wit_2.
Axiom proof_of_matrix_equal_gmp_return_wit_3 : matrix_equal_gmp_return_wit_3.
Axiom proof_of_matrix_equal_gmp_partial_solve_wit_1 : matrix_equal_gmp_partial_solve_wit_1.

End VC_Correct.
