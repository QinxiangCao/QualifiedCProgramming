From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.

Module Specs.
Module row_elim_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (entries: (@list Z)),
ALL (modulus: Z),
ALL (factor_value: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as pivot), ((_ as target), (_ as factor)))))) =>
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (modulus > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (rep_matrix entries n (n + 1 ) M ) ”
  &&  “ (mat_mod modulus n (n + 1 ) M ) ”
  &&  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) entries )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as pivot), ((_ as target), (_ as factor)))))) (_ : unit) =>
  (EX (eliminated_matrix: matrix)  (result_entries: (@list Z)) ,
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (M) (pivot) (target) (factor_value))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) result_entries )))
  F.
End row_elim_mod_gmp.
Module row_scale_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (entries: (@list Z)),
ALL (modulus: Z),
ALL (factor_value: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row), (_ as factor))))) =>
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (modulus > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (rep_matrix entries n (n + 1 ) M ) ”
  &&  “ (mat_mod modulus n (n + 1 ) M ) ”
  &&  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) entries )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row), (_ as factor))))) (_ : unit) =>
  (EX (scaled_matrix: matrix)  (result_entries: (@list Z)) ,
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (M) (row) (factor_value))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) result_entries )))
  F.
End row_scale_mod_gmp.
Module row_swap_mod_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (entries: (@list Z)),
ALL (modulus: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row1), (_ as row2))))) =>
  (“ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (rep_matrix entries n (n + 1 ) M ) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) entries )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row1), (_ as row2))))) (_ : unit) =>
  (EX (swapped_matrix: matrix)  (result_entries: (@list Z)) ,
  “ (swapped_matrix = (matrix_row_swap (M) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) result_entries )))
  F.
End row_swap_mod_gmp.
Module mpz_clear.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (value: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  ((store_Z x value )))
  (fun x (_ : unit) =>
  (EX (size: Z)  (capacity: Z)  (limbs_ptr: Z) ,
  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)))
  F.
End mpz_clear.
Module free_mpz_struct.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (capacity: Z),
ALL (limbs_ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End free_mpz_struct.
Module test_row_roundtrip_mod_gmp.
Definition default : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype :=
  fun F =>
ALL (original_matrix: matrix),
ALL (original_entries: (@list Z)),
ALL (modulus: Z),
ALL (scale_value: Z),
ALL (factor_value: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row1), ((_ as row2), ((_ as scale), (_ as factor))))))) =>
  (“ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row1), ((_ as row2), ((_ as scale), (_ as factor))))))) retval =>
  (EX (inverse_scale_value: Z)  (inverse_factor_value: Z)  (swapped_matrix: matrix)  (scaled_matrix: matrix)  (eliminated_matrix: matrix)  (after_inverse_elimination_matrix: matrix)  (after_inverse_scale_matrix: matrix)  (restored_matrix: matrix) ,
  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ”
  &&  “ (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ) ”
  &&  “ (retval = 1) ”
  &&  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )))
  F.
End test_row_roundtrip_mod_gmp.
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
Module create_inverse_coefficients_gmp.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  *  * struct "__mpz_struct";  *  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (scale_value: Z),
ALL (factor_value: Z),
ALL (modulus: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  *  * struct "__mpz_struct";  *  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as scale), ((_ as factor), ((_ as p), ((_ as inverse_scale), (_ as inverse_factor))))) =>
  (“ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale <> 0) ”
  &&  “ (inverse_factor <> 0) ”
  &&  “ (inverse_scale <> inverse_factor) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z p modulus )
  **  ((inverse_scale) # Ptr  |->_)
  **  ((inverse_factor) # Ptr  |->_)))
  (fun '((_ as scale), ((_ as factor), ((_ as p), ((_ as inverse_scale), (_ as inverse_factor))))) (_ : unit) =>
  (EX (inverse_scale_ptr: Z)  (inverse_factor_ptr: Z)  (inverse_scale_value: Z)  (inverse_factor_value: Z) ,
  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z p modulus )
  **  ((inverse_scale) # Ptr  |-> inverse_scale_ptr)
  **  ((inverse_factor) # Ptr  |-> inverse_factor_ptr)
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )))
  F.
End create_inverse_coefficients_gmp.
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
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) -> (matrix_eq_on rows cols left_matrix right_matrix )) ”
  &&  “ ((retval = 0) -> ~((matrix_eq_on rows cols left_matrix right_matrix ))) ”
  &&  “ (rep_matrix left_entries rows cols left_matrix ) ”
  &&  “ (rep_matrix right_entries rows cols right_matrix ) ”
  &&  (mpz_array left (rows * cols ) left_entries )
  **  (mpz_array right (rows * cols ) right_entries )))
  F.
End matrix_equal_gmp.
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
End Specs.

Module FnPtrSpec.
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
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module free_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End free_mpz_struct.
Module test_row_roundtrip_mod_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "test_row_roundtrip_mod_gmp" ) ) Specs.test_row_roundtrip_mod_gmp.default.
End test_row_roundtrip_mod_gmp.
Module free_matrix_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_matrix_gmp" ) ) Specs.free_matrix_gmp.default.
End free_matrix_gmp.
Module create_inverse_coefficients_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_inverse_coefficients_gmp" ) ) Specs.create_inverse_coefficients_gmp.default.
End create_inverse_coefficients_gmp.
Module matrix_equal_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "matrix_equal_gmp" ) ) Specs.matrix_equal_gmp.default.
End matrix_equal_gmp.
Module copy_matrix_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_matrix_gmp" ) ) Specs.copy_matrix_gmp.default.
End copy_matrix_gmp.
End FnPtrSpec.

(*----- Function test_row_roundtrip_mod_gmp -----*)

Definition test_row_roundtrip_mod_gmp_safety_wit_1 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z)  (PreH1 : (p <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (scale <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (2 <= n)) (PreH6 : (n <= 256)) (PreH7 : (prime modulus )) (PreH8 : (0 <= row1)) (PreH9 : (row1 < n)) (PreH10 : (0 <= row2)) (PreH11 : (row2 < n)) (PreH12 : (row1 <> row2)) (PreH13 : (0 < scale_value)) (PreH14 : (scale_value < modulus)) (PreH15 : (0 <= factor_value)) (PreH16 : (factor_value < modulus)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH21 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((( &( "work" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition test_row_roundtrip_mod_gmp_safety_wit_2 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z)  (PreH1 : (p <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (scale <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (2 <= n)) (PreH6 : (n <= 256)) (PreH7 : (prime modulus )) (PreH8 : (0 <= row1)) (PreH9 : (row1 < n)) (PreH10 : (0 <= row2)) (PreH11 : (row2 < n)) (PreH12 : (row1 <> row2)) (PreH13 : (0 < scale_value)) (PreH14 : (scale_value < modulus)) (PreH15 : (0 <= factor_value)) (PreH16 : (factor_value < modulus)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH21 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((( &( "work" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_row_roundtrip_mod_gmp_safety_wit_3 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (retval: Z)  (PreH1 : ((n * (n + 1 ) ) = 0)) (PreH2 : (retval = 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (scale <> 0)) (PreH6 : (factor <> 0)) (PreH7 : (2 <= n)) (PreH8 : (n <= 256)) (PreH9 : (prime modulus )) (PreH10 : (0 <= row1)) (PreH11 : (row1 < n)) (PreH12 : (0 <= row2)) (PreH13 : (row2 < n)) (PreH14 : (row1 <> row2)) (PreH15 : (0 < scale_value)) (PreH16 : (scale_value < modulus)) (PreH17 : (0 <= factor_value)) (PreH18 : (factor_value < modulus)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH22 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
|--
  “ False ”
.

Definition test_row_roundtrip_mod_gmp_safety_wit_4 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z))  (PreH1 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH2 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH3 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH4 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH5 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH6 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH7 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH8 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH10 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH11 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH12 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH13 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH14 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH15 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH16 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH17 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH18 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH19 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH20 : (inverse_scale_ptr <> 0)) (PreH21 : (inverse_factor_ptr <> 0)) (PreH22 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH23 : (0 <= inverse_scale_value)) (PreH24 : (inverse_scale_value < modulus)) (PreH25 : (0 <= inverse_factor_value)) (PreH26 : (inverse_factor_value < modulus)) (PreH27 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH28 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH29 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH30 : ((n * (n + 1 ) ) > 0)) (PreH31 : (retval <> 0)) (PreH32 : (p <> 0)) (PreH33 : (aug <> 0)) (PreH34 : (scale <> 0)) (PreH35 : (factor <> 0)) (PreH36 : (2 <= n)) (PreH37 : (n <= 256)) (PreH38 : (prime modulus )) (PreH39 : (0 <= row1)) (PreH40 : (row1 < n)) (PreH41 : (0 <= row2)) (PreH42 : (row2 < n)) (PreH43 : (row1 <> row2)) (PreH44 : (0 < scale_value)) (PreH45 : (scale_value < modulus)) (PreH46 : (0 <= factor_value)) (PreH47 : (factor_value < modulus)) (PreH48 : (0 <= (n * (n + 1 ) ))) (PreH49 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH50 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH51 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH52 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((( &( "result" ) )) # Bool  |->_)
  **  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition test_row_roundtrip_mod_gmp_safety_wit_5 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z))  (PreH1 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH2 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH3 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH4 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH5 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH6 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH7 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH8 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH10 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH11 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH12 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH13 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH14 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH15 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH16 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH17 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH18 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH19 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH20 : (inverse_scale_ptr <> 0)) (PreH21 : (inverse_factor_ptr <> 0)) (PreH22 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH23 : (0 <= inverse_scale_value)) (PreH24 : (inverse_scale_value < modulus)) (PreH25 : (0 <= inverse_factor_value)) (PreH26 : (inverse_factor_value < modulus)) (PreH27 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH28 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH29 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH30 : ((n * (n + 1 ) ) > 0)) (PreH31 : (retval <> 0)) (PreH32 : (p <> 0)) (PreH33 : (aug <> 0)) (PreH34 : (scale <> 0)) (PreH35 : (factor <> 0)) (PreH36 : (2 <= n)) (PreH37 : (n <= 256)) (PreH38 : (prime modulus )) (PreH39 : (0 <= row1)) (PreH40 : (row1 < n)) (PreH41 : (0 <= row2)) (PreH42 : (row2 < n)) (PreH43 : (row1 <> row2)) (PreH44 : (0 < scale_value)) (PreH45 : (scale_value < modulus)) (PreH46 : (0 <= factor_value)) (PreH47 : (factor_value < modulus)) (PreH48 : (0 <= (n * (n + 1 ) ))) (PreH49 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH50 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH51 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH52 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((( &( "result" ) )) # Bool  |->_)
  **  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_row_roundtrip_mod_gmp_safety_wit_6 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z)) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) (PreH4 : ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix )))) (PreH5 : (rep_matrix result_entries_6 n (n + 1 ) restored_matrix )) (PreH6 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH17 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH20 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH26 : (inverse_scale_ptr <> 0)) (PreH27 : (inverse_factor_ptr <> 0)) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH29 : (0 <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : (0 <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH34 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH35 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH36 : ((n * (n + 1 ) ) > 0)) (PreH37 : (retval <> 0)) (PreH38 : (p <> 0)) (PreH39 : (aug <> 0)) (PreH40 : (scale <> 0)) (PreH41 : (factor <> 0)) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : (prime modulus )) (PreH45 : (0 <= row1)) (PreH46 : (row1 < n)) (PreH47 : (0 <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 <> row2)) (PreH50 : (0 < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : (0 <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : (0 <= (n * (n + 1 ) ))) (PreH55 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH56 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH58 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "result" ) )) # Bool  |-> retval_2)
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition test_row_roundtrip_mod_gmp_safety_wit_7 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z)) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) (PreH4 : ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix )))) (PreH5 : (rep_matrix result_entries_6 n (n + 1 ) restored_matrix )) (PreH6 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH17 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH20 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH26 : (inverse_scale_ptr <> 0)) (PreH27 : (inverse_factor_ptr <> 0)) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH29 : (0 <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : (0 <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH34 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH35 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH36 : ((n * (n + 1 ) ) > 0)) (PreH37 : (retval <> 0)) (PreH38 : (p <> 0)) (PreH39 : (aug <> 0)) (PreH40 : (scale <> 0)) (PreH41 : (factor <> 0)) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : (prime modulus )) (PreH45 : (0 <= row1)) (PreH46 : (row1 < n)) (PreH47 : (0 <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 <> row2)) (PreH50 : (0 < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : (0 <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : (0 <= (n * (n + 1 ) ))) (PreH55 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH56 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH58 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "result" ) )) # Bool  |-> retval_2)
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_row_roundtrip_mod_gmp_return_wit_1 :=
(
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z)) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) (PreH4 : ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix )))) (PreH5 : (rep_matrix result_entries_6 n (n + 1 ) restored_matrix )) (PreH6 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH17 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH20 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH26 : (inverse_scale_ptr <> 0)) (PreH27 : (inverse_factor_ptr <> 0)) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH29 : (0 <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : (0 <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH34 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH35 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH36 : ((n * (n + 1 ) ) > 0)) (PreH37 : (retval <> 0)) (PreH38 : (p <> 0)) (PreH39 : (aug <> 0)) (PreH40 : (scale <> 0)) (PreH41 : (factor <> 0)) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : (prime modulus )) (PreH45 : (0 <= row1)) (PreH46 : (row1 < n)) (PreH47 : (0 <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 <> row2)) (PreH50 : (0 < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : (0 <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : (0 <= (n * (n + 1 ) ))) (PreH55 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH56 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH58 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
|--
  EX (inverse_scale_value_2: Z)  (inverse_factor_value_2: Z)  (swapped_matrix_3: matrix)  (scaled_matrix_3: matrix)  (eliminated_matrix_3: matrix)  (after_inverse_elimination_matrix_2: matrix)  (after_inverse_scale_matrix_2: matrix)  (restored_matrix_2: matrix) ,
  “ (mod_inverse_spec modulus scale_value inverse_scale_value_2 ) ”
  &&  “ (0 <= inverse_factor_value_2) ”
  &&  “ (inverse_factor_value_2 < modulus) ”
  &&  “ (((factor_value + inverse_factor_value_2 ) % ( modulus ) ) = 0) ”
  &&  “ (swapped_matrix_3 = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (scaled_matrix_3 = (matrix_row_scale_mod (modulus) (swapped_matrix_3) (row1) (scale_value))) ”
  &&  “ (eliminated_matrix_3 = (matrix_row_elim_mod (modulus) (scaled_matrix_3) (row1) (row2) (factor_value))) ”
  &&  “ (after_inverse_elimination_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix_3) (row1) (row2) (inverse_factor_value_2))) ”
  &&  “ (after_inverse_scale_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix_2) (row1) (inverse_scale_value_2))) ”
  &&  “ (restored_matrix_2 = (matrix_row_swap (after_inverse_scale_matrix_2) (row1) (row2))) ”
  &&  “ (matrix_eq_on n (n + 1 ) restored_matrix_2 original_matrix ) ”
  &&  “ (retval_2 = 1) ”
  &&  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
) \/
(
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z)) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) (PreH4 : ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix )))) (PreH5 : (rep_matrix result_entries_6 n (n + 1 ) restored_matrix )) (PreH6 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH17 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH20 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH26 : (inverse_scale_ptr <> 0)) (PreH27 : (inverse_factor_ptr <> 0)) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH29 : (0 <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : (0 <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH34 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH35 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH36 : ((n * (n + 1 ) ) > 0)) (PreH37 : (retval <> 0)) (PreH38 : (p <> 0)) (PreH39 : (aug <> 0)) (PreH40 : (scale <> 0)) (PreH41 : (factor <> 0)) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : (prime modulus )) (PreH45 : (0 <= row1)) (PreH46 : (row1 < n)) (PreH47 : (0 <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 <> row2)) (PreH50 : (0 < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : (0 <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : (0 <= (n * (n + 1 ) ))) (PreH55 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH56 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH58 : (mat_mod modulus n (n + 1 ) original_matrix )),
  TT && emp 
|--
  EX (inverse_scale_value_2: Z)  (inverse_factor_value_2: Z) ,
  “ (mod_inverse_spec modulus scale_value inverse_scale_value_2 ) ”
  &&  “ (0 <= inverse_factor_value_2) ”
  &&  “ (inverse_factor_value_2 < modulus) ”
  &&  “ (((factor_value + inverse_factor_value_2 ) % ( modulus ) ) = 0) ”
  &&  “ (matrix_eq_on n (n + 1 ) (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value_2))) (row1) (inverse_scale_value_2))) (row1) (row2)) original_matrix ) ”
  &&  “ (retval_2 = 1) ”
  &&  emp
).

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_1 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z)  (PreH1 : (p <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (scale <> 0)) (PreH4 : (factor <> 0)) (PreH5 : (2 <= n)) (PreH6 : (n <= 256)) (PreH7 : (prime modulus )) (PreH8 : (0 <= row1)) (PreH9 : (row1 < n)) (PreH10 : (0 <= row2)) (PreH11 : (row2 < n)) (PreH12 : (row1 <> row2)) (PreH13 : (0 < scale_value)) (PreH14 : (scale_value < modulus)) (PreH15 : (0 <= factor_value)) (PreH16 : (factor_value < modulus)) (PreH17 : (0 <= (n * (n + 1 ) ))) (PreH18 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH19 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH20 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH21 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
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
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure :=
(
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (retval: Z)  (PreH1 : ((n * (n + 1 ) ) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (scale <> 0)) (PreH6 : (factor <> 0)) (PreH7 : (2 <= n)) (PreH8 : (n <= 256)) (PreH9 : (prime modulus )) (PreH10 : (0 <= row1)) (PreH11 : (row1 < n)) (PreH12 : (0 <= row2)) (PreH13 : (row2 < n)) (PreH14 : (row1 <> row2)) (PreH15 : (0 < scale_value)) (PreH16 : (scale_value < modulus)) (PreH17 : (0 <= factor_value)) (PreH18 : (factor_value < modulus)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH22 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((( &( "inverse_factor" ) )) # Ptr  |->_)
  **  ((( &( "inverse_scale" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
|--
  “ (( &( "inverse_scale" ) ) <> ( &( "inverse_factor" ) )) ”
  &&  “ (( &( "inverse_factor" ) ) <> 0) ”
  &&  “ (( &( "inverse_scale" ) ) <> 0) ”
) \/
(
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (retval: Z)  (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((n * (n + 1 ) ) > 0)) (PreH8 : (retval <> 0)) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (scale <> 0)) (PreH12 : (factor <> 0)) (PreH13 : (2 <= n)) (PreH14 : (n <= 256)) (PreH15 : (prime modulus )) (PreH16 : (0 <= row1)) (PreH17 : (row1 < n)) (PreH18 : (0 <= row2)) (PreH19 : (row2 < n)) (PreH20 : (row1 <> row2)) (PreH21 : (0 < scale_value)) (PreH22 : (scale_value < modulus)) (PreH23 : (0 <= factor_value)) (PreH24 : (factor_value < modulus)) (PreH25 : (0 <= (n * (n + 1 ) ))) (PreH26 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH27 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH29 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((( &( "inverse_factor" ) )) # Ptr  |->_)
  **  ((( &( "inverse_scale" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
|--
  “ (( &( "inverse_scale" ) ) <> 0) ”
  &&  “ (( &( "inverse_factor" ) ) <> 0) ”
  &&  “ (( &( "inverse_scale" ) ) <> ( &( "inverse_factor" ) )) ”
).

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_1 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (retval: Z)  (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((n * (n + 1 ) ) > 0)) (PreH8 : (retval <> 0)) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (scale <> 0)) (PreH12 : (factor <> 0)) (PreH13 : (2 <= n)) (PreH14 : (n <= 256)) (PreH15 : (prime modulus )) (PreH16 : (0 <= row1)) (PreH17 : (row1 < n)) (PreH18 : (0 <= row2)) (PreH19 : (row2 < n)) (PreH20 : (row1 <> row2)) (PreH21 : (0 < scale_value)) (PreH22 : (scale_value < modulus)) (PreH23 : (0 <= factor_value)) (PreH24 : (factor_value < modulus)) (PreH25 : (0 <= (n * (n + 1 ) ))) (PreH26 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH27 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH29 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((( &( "inverse_factor" ) )) # Ptr  |->_)
  **  ((( &( "inverse_scale" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
|--
  “ (( &( "inverse_scale" ) ) <> 0) ”
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_2 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (retval: Z)  (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((n * (n + 1 ) ) > 0)) (PreH8 : (retval <> 0)) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (scale <> 0)) (PreH12 : (factor <> 0)) (PreH13 : (2 <= n)) (PreH14 : (n <= 256)) (PreH15 : (prime modulus )) (PreH16 : (0 <= row1)) (PreH17 : (row1 < n)) (PreH18 : (0 <= row2)) (PreH19 : (row2 < n)) (PreH20 : (row1 <> row2)) (PreH21 : (0 < scale_value)) (PreH22 : (scale_value < modulus)) (PreH23 : (0 <= factor_value)) (PreH24 : (factor_value < modulus)) (PreH25 : (0 <= (n * (n + 1 ) ))) (PreH26 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH27 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH29 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((( &( "inverse_factor" ) )) # Ptr  |->_)
  **  ((( &( "inverse_scale" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
|--
  “ (( &( "inverse_factor" ) ) <> 0) ”
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_3 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (retval: Z)  (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((n * (n + 1 ) ) > 0)) (PreH8 : (retval <> 0)) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (scale <> 0)) (PreH12 : (factor <> 0)) (PreH13 : (2 <= n)) (PreH14 : (n <= 256)) (PreH15 : (prime modulus )) (PreH16 : (0 <= row1)) (PreH17 : (row1 < n)) (PreH18 : (0 <= row2)) (PreH19 : (row2 < n)) (PreH20 : (row1 <> row2)) (PreH21 : (0 < scale_value)) (PreH22 : (scale_value < modulus)) (PreH23 : (0 <= factor_value)) (PreH24 : (factor_value < modulus)) (PreH25 : (0 <= (n * (n + 1 ) ))) (PreH26 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH27 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH28 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH29 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((( &( "inverse_factor" ) )) # Ptr  |->_)
  **  ((( &( "inverse_scale" ) )) # Ptr  |->_)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
|--
  “ (( &( "inverse_scale" ) ) <> ( &( "inverse_factor" ) )) ”
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_2_aux :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (retval: Z)  (PreH1 : ((n * (n + 1 ) ) > 0)) (PreH2 : (retval <> 0)) (PreH3 : (p <> 0)) (PreH4 : (aug <> 0)) (PreH5 : (scale <> 0)) (PreH6 : (factor <> 0)) (PreH7 : (2 <= n)) (PreH8 : (n <= 256)) (PreH9 : (prime modulus )) (PreH10 : (0 <= row1)) (PreH11 : (row1 < n)) (PreH12 : (0 <= row2)) (PreH13 : (row2 < n)) (PreH14 : (row1 <> row2)) (PreH15 : (0 < scale_value)) (PreH16 : (scale_value < modulus)) (PreH17 : (0 <= factor_value)) (PreH18 : (factor_value < modulus)) (PreH19 : (0 <= (n * (n + 1 ) ))) (PreH20 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH21 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH22 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
|--
  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (( &( "inverse_scale" ) ) <> 0) ”
  &&  “ (( &( "inverse_factor" ) ) <> 0) ”
  &&  “ (( &( "inverse_scale" ) ) <> ( &( "inverse_factor" ) )) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_2 := test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure -> test_row_roundtrip_mod_gmp_partial_solve_wit_2_aux.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_3 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z)  (PreH1 : (inverse_scale_ptr <> 0)) (PreH2 : (inverse_factor_ptr <> 0)) (PreH3 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH4 : (0 <= inverse_scale_value)) (PreH5 : (inverse_scale_value < modulus)) (PreH6 : (0 <= inverse_factor_value)) (PreH7 : (inverse_factor_value < modulus)) (PreH8 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH9 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH10 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH11 : ((n * (n + 1 ) ) > 0)) (PreH12 : (retval <> 0)) (PreH13 : (p <> 0)) (PreH14 : (aug <> 0)) (PreH15 : (scale <> 0)) (PreH16 : (factor <> 0)) (PreH17 : (2 <= n)) (PreH18 : (n <= 256)) (PreH19 : (prime modulus )) (PreH20 : (0 <= row1)) (PreH21 : (row1 < n)) (PreH22 : (0 <= row2)) (PreH23 : (row2 < n)) (PreH24 : (row1 <> row2)) (PreH25 : (0 < scale_value)) (PreH26 : (scale_value < modulus)) (PreH27 : (0 <= factor_value)) (PreH28 : (factor_value < modulus)) (PreH29 : (0 <= (n * (n + 1 ) ))) (PreH30 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH31 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH32 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH33 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
|--
  “ (retval <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) original_entries )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure :=
(
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z))  (PreH1 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH2 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH3 : (inverse_scale_ptr <> 0)) (PreH4 : (inverse_factor_ptr <> 0)) (PreH5 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH6 : (0 <= inverse_scale_value)) (PreH7 : (inverse_scale_value < modulus)) (PreH8 : (0 <= inverse_factor_value)) (PreH9 : (inverse_factor_value < modulus)) (PreH10 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH11 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH12 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH13 : ((n * (n + 1 ) ) > 0)) (PreH14 : (retval <> 0)) (PreH15 : (p <> 0)) (PreH16 : (aug <> 0)) (PreH17 : (scale <> 0)) (PreH18 : (factor <> 0)) (PreH19 : (2 <= n)) (PreH20 : (n <= 256)) (PreH21 : (prime modulus )) (PreH22 : (0 <= row1)) (PreH23 : (row1 < n)) (PreH24 : (0 <= row2)) (PreH25 : (row2 < n)) (PreH26 : (row1 <> row2)) (PreH27 : (0 < scale_value)) (PreH28 : (scale_value < modulus)) (PreH29 : (0 <= factor_value)) (PreH30 : (factor_value < modulus)) (PreH31 : (0 <= (n * (n + 1 ) ))) (PreH32 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH33 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH34 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH35 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ (mat_mod modulus n (n + 1 ) swapped_matrix ) ”
) \/
(
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z))  (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH8 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH9 : (inverse_scale_ptr <> 0)) (PreH10 : (inverse_factor_ptr <> 0)) (PreH11 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH12 : (0 <= inverse_scale_value)) (PreH13 : (inverse_scale_value < modulus)) (PreH14 : (0 <= inverse_factor_value)) (PreH15 : (inverse_factor_value < modulus)) (PreH16 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH17 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH18 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH19 : ((n * (n + 1 ) ) > 0)) (PreH20 : (retval <> 0)) (PreH21 : (p <> 0)) (PreH22 : (aug <> 0)) (PreH23 : (scale <> 0)) (PreH24 : (factor <> 0)) (PreH25 : (2 <= n)) (PreH26 : (n <= 256)) (PreH27 : (prime modulus )) (PreH28 : (0 <= row1)) (PreH29 : (row1 < n)) (PreH30 : (0 <= row2)) (PreH31 : (row2 < n)) (PreH32 : (row1 <> row2)) (PreH33 : (0 < scale_value)) (PreH34 : (scale_value < modulus)) (PreH35 : (0 <= factor_value)) (PreH36 : (factor_value < modulus)) (PreH37 : (0 <= (n * (n + 1 ) ))) (PreH38 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH39 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH40 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH41 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ (mat_mod modulus n (n + 1 ) swapped_matrix ) ”
).

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure_split_goal_1 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z))  (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH8 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH9 : (inverse_scale_ptr <> 0)) (PreH10 : (inverse_factor_ptr <> 0)) (PreH11 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH12 : (0 <= inverse_scale_value)) (PreH13 : (inverse_scale_value < modulus)) (PreH14 : (0 <= inverse_factor_value)) (PreH15 : (inverse_factor_value < modulus)) (PreH16 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH17 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH18 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH19 : ((n * (n + 1 ) ) > 0)) (PreH20 : (retval <> 0)) (PreH21 : (p <> 0)) (PreH22 : (aug <> 0)) (PreH23 : (scale <> 0)) (PreH24 : (factor <> 0)) (PreH25 : (2 <= n)) (PreH26 : (n <= 256)) (PreH27 : (prime modulus )) (PreH28 : (0 <= row1)) (PreH29 : (row1 < n)) (PreH30 : (0 <= row2)) (PreH31 : (row2 < n)) (PreH32 : (row1 <> row2)) (PreH33 : (0 < scale_value)) (PreH34 : (scale_value < modulus)) (PreH35 : (0 <= factor_value)) (PreH36 : (factor_value < modulus)) (PreH37 : (0 <= (n * (n + 1 ) ))) (PreH38 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH39 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH40 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH41 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ (mat_mod modulus n (n + 1 ) swapped_matrix ) ”
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_4_aux :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z))  (PreH1 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH2 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH3 : (inverse_scale_ptr <> 0)) (PreH4 : (inverse_factor_ptr <> 0)) (PreH5 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH6 : (0 <= inverse_scale_value)) (PreH7 : (inverse_scale_value < modulus)) (PreH8 : (0 <= inverse_factor_value)) (PreH9 : (inverse_factor_value < modulus)) (PreH10 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH11 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH12 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH13 : ((n * (n + 1 ) ) > 0)) (PreH14 : (retval <> 0)) (PreH15 : (p <> 0)) (PreH16 : (aug <> 0)) (PreH17 : (scale <> 0)) (PreH18 : (factor <> 0)) (PreH19 : (2 <= n)) (PreH20 : (n <= 256)) (PreH21 : (prime modulus )) (PreH22 : (0 <= row1)) (PreH23 : (row1 < n)) (PreH24 : (0 <= row2)) (PreH25 : (row2 < n)) (PreH26 : (row1 <> row2)) (PreH27 : (0 < scale_value)) (PreH28 : (scale_value < modulus)) (PreH29 : (0 <= factor_value)) (PreH30 : (factor_value < modulus)) (PreH31 : (0 <= (n * (n + 1 ) ))) (PreH32 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH33 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH34 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH35 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries )
  **  (store_Z scale scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (modulus > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) swapped_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries )
  **  (store_Z factor factor_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_4 := test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure -> test_row_roundtrip_mod_gmp_partial_solve_wit_4_aux.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_5 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z))  (PreH1 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH2 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH3 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH4 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH5 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH6 : (inverse_scale_ptr <> 0)) (PreH7 : (inverse_factor_ptr <> 0)) (PreH8 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH9 : (0 <= inverse_scale_value)) (PreH10 : (inverse_scale_value < modulus)) (PreH11 : (0 <= inverse_factor_value)) (PreH12 : (inverse_factor_value < modulus)) (PreH13 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH14 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH15 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH16 : ((n * (n + 1 ) ) > 0)) (PreH17 : (retval <> 0)) (PreH18 : (p <> 0)) (PreH19 : (aug <> 0)) (PreH20 : (scale <> 0)) (PreH21 : (factor <> 0)) (PreH22 : (2 <= n)) (PreH23 : (n <= 256)) (PreH24 : (prime modulus )) (PreH25 : (0 <= row1)) (PreH26 : (row1 < n)) (PreH27 : (0 <= row2)) (PreH28 : (row2 < n)) (PreH29 : (row1 <> row2)) (PreH30 : (0 < scale_value)) (PreH31 : (scale_value < modulus)) (PreH32 : (0 <= factor_value)) (PreH33 : (factor_value < modulus)) (PreH34 : (0 <= (n * (n + 1 ) ))) (PreH35 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH36 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH37 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH38 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z scale scale_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_2 )
  **  (store_Z factor factor_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (modulus > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_2 )
  **  (store_Z scale scale_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_6 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z))  (PreH1 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH2 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH3 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH4 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH5 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH6 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH7 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH8 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH9 : (inverse_scale_ptr <> 0)) (PreH10 : (inverse_factor_ptr <> 0)) (PreH11 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH12 : (0 <= inverse_scale_value)) (PreH13 : (inverse_scale_value < modulus)) (PreH14 : (0 <= inverse_factor_value)) (PreH15 : (inverse_factor_value < modulus)) (PreH16 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH17 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH18 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH19 : ((n * (n + 1 ) ) > 0)) (PreH20 : (retval <> 0)) (PreH21 : (p <> 0)) (PreH22 : (aug <> 0)) (PreH23 : (scale <> 0)) (PreH24 : (factor <> 0)) (PreH25 : (2 <= n)) (PreH26 : (n <= 256)) (PreH27 : (prime modulus )) (PreH28 : (0 <= row1)) (PreH29 : (row1 < n)) (PreH30 : (0 <= row2)) (PreH31 : (row2 < n)) (PreH32 : (row1 <> row2)) (PreH33 : (0 < scale_value)) (PreH34 : (scale_value < modulus)) (PreH35 : (0 <= factor_value)) (PreH36 : (factor_value < modulus)) (PreH37 : (0 <= (n * (n + 1 ) ))) (PreH38 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH39 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH40 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH41 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_3 )
  **  (store_Z scale scale_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (modulus > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_3 )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_7 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z))  (PreH1 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH2 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH3 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH4 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH5 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH6 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH7 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH8 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH9 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH10 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH11 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH12 : (inverse_scale_ptr <> 0)) (PreH13 : (inverse_factor_ptr <> 0)) (PreH14 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH15 : (0 <= inverse_scale_value)) (PreH16 : (inverse_scale_value < modulus)) (PreH17 : (0 <= inverse_factor_value)) (PreH18 : (inverse_factor_value < modulus)) (PreH19 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH20 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH21 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH22 : ((n * (n + 1 ) ) > 0)) (PreH23 : (retval <> 0)) (PreH24 : (p <> 0)) (PreH25 : (aug <> 0)) (PreH26 : (scale <> 0)) (PreH27 : (factor <> 0)) (PreH28 : (2 <= n)) (PreH29 : (n <= 256)) (PreH30 : (prime modulus )) (PreH31 : (0 <= row1)) (PreH32 : (row1 < n)) (PreH33 : (0 <= row2)) (PreH34 : (row2 < n)) (PreH35 : (row1 <> row2)) (PreH36 : (0 < scale_value)) (PreH37 : (scale_value < modulus)) (PreH38 : (0 <= factor_value)) (PreH39 : (factor_value < modulus)) (PreH40 : (0 <= (n * (n + 1 ) ))) (PreH41 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH42 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH43 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH44 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_4 )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_4 )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure :=
(
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z))  (PreH1 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH2 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH3 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH4 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH5 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH6 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH7 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH8 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH9 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH10 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH11 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH12 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH13 : (inverse_scale_ptr <> 0)) (PreH14 : (inverse_factor_ptr <> 0)) (PreH15 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH16 : (0 <= inverse_scale_value)) (PreH17 : (inverse_scale_value < modulus)) (PreH18 : (0 <= inverse_factor_value)) (PreH19 : (inverse_factor_value < modulus)) (PreH20 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH21 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH22 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH23 : ((n * (n + 1 ) ) > 0)) (PreH24 : (retval <> 0)) (PreH25 : (p <> 0)) (PreH26 : (aug <> 0)) (PreH27 : (scale <> 0)) (PreH28 : (factor <> 0)) (PreH29 : (2 <= n)) (PreH30 : (n <= 256)) (PreH31 : (prime modulus )) (PreH32 : (0 <= row1)) (PreH33 : (row1 < n)) (PreH34 : (0 <= row2)) (PreH35 : (row2 < n)) (PreH36 : (row1 <> row2)) (PreH37 : (0 < scale_value)) (PreH38 : (scale_value < modulus)) (PreH39 : (0 <= factor_value)) (PreH40 : (factor_value < modulus)) (PreH41 : (0 <= (n * (n + 1 ) ))) (PreH42 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH43 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH44 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH45 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_4 )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ (mat_mod modulus n (n + 1 ) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value)) ) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value)) ) ”
) \/
(
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z))  (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH8 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH10 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH11 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH12 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH13 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH14 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH15 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH16 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH17 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH18 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH19 : (inverse_scale_ptr <> 0)) (PreH20 : (inverse_factor_ptr <> 0)) (PreH21 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH22 : (0 <= inverse_scale_value)) (PreH23 : (inverse_scale_value < modulus)) (PreH24 : (0 <= inverse_factor_value)) (PreH25 : (inverse_factor_value < modulus)) (PreH26 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH27 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH28 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH29 : ((n * (n + 1 ) ) > 0)) (PreH30 : (retval <> 0)) (PreH31 : (p <> 0)) (PreH32 : (aug <> 0)) (PreH33 : (scale <> 0)) (PreH34 : (factor <> 0)) (PreH35 : (2 <= n)) (PreH36 : (n <= 256)) (PreH37 : (prime modulus )) (PreH38 : (0 <= row1)) (PreH39 : (row1 < n)) (PreH40 : (0 <= row2)) (PreH41 : (row2 < n)) (PreH42 : (row1 <> row2)) (PreH43 : (0 < scale_value)) (PreH44 : (scale_value < modulus)) (PreH45 : (0 <= factor_value)) (PreH46 : (factor_value < modulus)) (PreH47 : (0 <= (n * (n + 1 ) ))) (PreH48 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH49 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH50 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH51 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_4 )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ (rep_matrix result_entries_4 n (n + 1 ) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value)) ) ”
  &&  “ (mat_mod modulus n (n + 1 ) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value)) ) ”
).

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_1 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z))  (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH8 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH10 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH11 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH12 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH13 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH14 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH15 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH16 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH17 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH18 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH19 : (inverse_scale_ptr <> 0)) (PreH20 : (inverse_factor_ptr <> 0)) (PreH21 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH22 : (0 <= inverse_scale_value)) (PreH23 : (inverse_scale_value < modulus)) (PreH24 : (0 <= inverse_factor_value)) (PreH25 : (inverse_factor_value < modulus)) (PreH26 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH27 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH28 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH29 : ((n * (n + 1 ) ) > 0)) (PreH30 : (retval <> 0)) (PreH31 : (p <> 0)) (PreH32 : (aug <> 0)) (PreH33 : (scale <> 0)) (PreH34 : (factor <> 0)) (PreH35 : (2 <= n)) (PreH36 : (n <= 256)) (PreH37 : (prime modulus )) (PreH38 : (0 <= row1)) (PreH39 : (row1 < n)) (PreH40 : (0 <= row2)) (PreH41 : (row2 < n)) (PreH42 : (row1 <> row2)) (PreH43 : (0 < scale_value)) (PreH44 : (scale_value < modulus)) (PreH45 : (0 <= factor_value)) (PreH46 : (factor_value < modulus)) (PreH47 : (0 <= (n * (n + 1 ) ))) (PreH48 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH49 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH50 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH51 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_4 )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ (rep_matrix result_entries_4 n (n + 1 ) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value)) ) ”
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_2 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z))  (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH8 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH10 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH11 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH12 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH13 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH14 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH15 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH16 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH17 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH18 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH19 : (inverse_scale_ptr <> 0)) (PreH20 : (inverse_factor_ptr <> 0)) (PreH21 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH22 : (0 <= inverse_scale_value)) (PreH23 : (inverse_scale_value < modulus)) (PreH24 : (0 <= inverse_factor_value)) (PreH25 : (inverse_factor_value < modulus)) (PreH26 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH27 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH28 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH29 : ((n * (n + 1 ) ) > 0)) (PreH30 : (retval <> 0)) (PreH31 : (p <> 0)) (PreH32 : (aug <> 0)) (PreH33 : (scale <> 0)) (PreH34 : (factor <> 0)) (PreH35 : (2 <= n)) (PreH36 : (n <= 256)) (PreH37 : (prime modulus )) (PreH38 : (0 <= row1)) (PreH39 : (row1 < n)) (PreH40 : (0 <= row2)) (PreH41 : (row2 < n)) (PreH42 : (row1 <> row2)) (PreH43 : (0 < scale_value)) (PreH44 : (scale_value < modulus)) (PreH45 : (0 <= factor_value)) (PreH46 : (factor_value < modulus)) (PreH47 : (0 <= (n * (n + 1 ) ))) (PreH48 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH49 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH50 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH51 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_4 )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  ((( &( "inverse_scale" ) )) # Ptr  |-> inverse_scale_ptr)
  **  ((( &( "inverse_factor" ) )) # Ptr  |-> inverse_factor_ptr)
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  ((( &( "work" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row1" ) )) # Int  |-> row1)
  **  ((( &( "row2" ) )) # Int  |-> row2)
  **  ((( &( "scale" ) )) # Ptr  |-> scale)
  **  ((( &( "factor" ) )) # Ptr  |-> factor)
|--
  “ (mat_mod modulus n (n + 1 ) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value)) ) ”
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_8_aux :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z))  (PreH1 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH2 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH3 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH4 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH5 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH6 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH7 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH8 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH9 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH10 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH11 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH12 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH13 : (inverse_scale_ptr <> 0)) (PreH14 : (inverse_factor_ptr <> 0)) (PreH15 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH16 : (0 <= inverse_scale_value)) (PreH17 : (inverse_scale_value < modulus)) (PreH18 : (0 <= inverse_factor_value)) (PreH19 : (inverse_factor_value < modulus)) (PreH20 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH21 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH22 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH23 : ((n * (n + 1 ) ) > 0)) (PreH24 : (retval <> 0)) (PreH25 : (p <> 0)) (PreH26 : (aug <> 0)) (PreH27 : (scale <> 0)) (PreH28 : (factor <> 0)) (PreH29 : (2 <= n)) (PreH30 : (n <= 256)) (PreH31 : (prime modulus )) (PreH32 : (0 <= row1)) (PreH33 : (row1 < n)) (PreH34 : (0 <= row2)) (PreH35 : (row2 < n)) (PreH36 : (row1 <> row2)) (PreH37 : (0 < scale_value)) (PreH38 : (scale_value < modulus)) (PreH39 : (0 <= factor_value)) (PreH40 : (factor_value < modulus)) (PreH41 : (0 <= (n * (n + 1 ) ))) (PreH42 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH43 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH44 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH45 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_4 )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (modulus > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) after_inverse_elimination_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) after_inverse_elimination_matrix ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_4 )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_8 := test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure -> test_row_roundtrip_mod_gmp_partial_solve_wit_8_aux.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_9 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z))  (PreH1 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH2 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH3 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH4 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH5 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH6 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH7 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH8 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH9 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH10 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH11 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH12 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH14 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH15 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH16 : (inverse_scale_ptr <> 0)) (PreH17 : (inverse_factor_ptr <> 0)) (PreH18 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH19 : (0 <= inverse_scale_value)) (PreH20 : (inverse_scale_value < modulus)) (PreH21 : (0 <= inverse_factor_value)) (PreH22 : (inverse_factor_value < modulus)) (PreH23 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH24 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH25 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH26 : ((n * (n + 1 ) ) > 0)) (PreH27 : (retval <> 0)) (PreH28 : (p <> 0)) (PreH29 : (aug <> 0)) (PreH30 : (scale <> 0)) (PreH31 : (factor <> 0)) (PreH32 : (2 <= n)) (PreH33 : (n <= 256)) (PreH34 : (prime modulus )) (PreH35 : (0 <= row1)) (PreH36 : (row1 < n)) (PreH37 : (0 <= row2)) (PreH38 : (row2 < n)) (PreH39 : (row1 <> row2)) (PreH40 : (0 < scale_value)) (PreH41 : (scale_value < modulus)) (PreH42 : (0 <= factor_value)) (PreH43 : (factor_value < modulus)) (PreH44 : (0 <= (n * (n + 1 ) ))) (PreH45 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH46 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH47 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH48 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_5 )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_5 )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_10 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z))  (PreH1 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH2 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH3 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH4 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH5 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH6 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH7 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH8 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH9 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH10 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH12 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH13 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH14 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH15 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH16 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH17 : (inverse_scale_ptr <> 0)) (PreH18 : (inverse_factor_ptr <> 0)) (PreH19 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH20 : (0 <= inverse_scale_value)) (PreH21 : (inverse_scale_value < modulus)) (PreH22 : (0 <= inverse_factor_value)) (PreH23 : (inverse_factor_value < modulus)) (PreH24 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH25 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH26 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH27 : ((n * (n + 1 ) ) > 0)) (PreH28 : (retval <> 0)) (PreH29 : (p <> 0)) (PreH30 : (aug <> 0)) (PreH31 : (scale <> 0)) (PreH32 : (factor <> 0)) (PreH33 : (2 <= n)) (PreH34 : (n <= 256)) (PreH35 : (prime modulus )) (PreH36 : (0 <= row1)) (PreH37 : (row1 < n)) (PreH38 : (0 <= row2)) (PreH39 : (row2 < n)) (PreH40 : (row1 <> row2)) (PreH41 : (0 < scale_value)) (PreH42 : (scale_value < modulus)) (PreH43 : (0 <= factor_value)) (PreH44 : (factor_value < modulus)) (PreH45 : (0 <= (n * (n + 1 ) ))) (PreH46 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH47 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH48 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH49 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_5 )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (retval <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) (matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value)) ) ”
  &&  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_5 )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_11 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z))  (PreH1 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH2 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH3 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH4 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH5 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH6 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH7 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH8 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH10 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH11 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH12 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH13 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH14 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH15 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH16 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH17 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH18 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH19 : (inverse_scale_ptr <> 0)) (PreH20 : (inverse_factor_ptr <> 0)) (PreH21 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH22 : (0 <= inverse_scale_value)) (PreH23 : (inverse_scale_value < modulus)) (PreH24 : (0 <= inverse_factor_value)) (PreH25 : (inverse_factor_value < modulus)) (PreH26 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH27 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH28 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH29 : ((n * (n + 1 ) ) > 0)) (PreH30 : (retval <> 0)) (PreH31 : (p <> 0)) (PreH32 : (aug <> 0)) (PreH33 : (scale <> 0)) (PreH34 : (factor <> 0)) (PreH35 : (2 <= n)) (PreH36 : (n <= 256)) (PreH37 : (prime modulus )) (PreH38 : (0 <= row1)) (PreH39 : (row1 < n)) (PreH40 : (0 <= row2)) (PreH41 : (row2 < n)) (PreH42 : (row1 <> row2)) (PreH43 : (0 < scale_value)) (PreH44 : (scale_value < modulus)) (PreH45 : (0 <= factor_value)) (PreH46 : (factor_value < modulus)) (PreH47 : (0 <= (n * (n + 1 ) ))) (PreH48 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH49 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH50 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH51 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 ) ”
  &&  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_12 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z))  (PreH1 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH2 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH3 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH4 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH5 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH6 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH7 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH8 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH10 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH11 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH12 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH13 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH14 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH15 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH16 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH17 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH18 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH19 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH20 : (inverse_scale_ptr <> 0)) (PreH21 : (inverse_factor_ptr <> 0)) (PreH22 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH23 : (0 <= inverse_scale_value)) (PreH24 : (inverse_scale_value < modulus)) (PreH25 : (0 <= inverse_factor_value)) (PreH26 : (inverse_factor_value < modulus)) (PreH27 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH28 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH29 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH30 : ((n * (n + 1 ) ) > 0)) (PreH31 : (retval <> 0)) (PreH32 : (p <> 0)) (PreH33 : (aug <> 0)) (PreH34 : (scale <> 0)) (PreH35 : (factor <> 0)) (PreH36 : (2 <= n)) (PreH37 : (n <= 256)) (PreH38 : (prime modulus )) (PreH39 : (0 <= row1)) (PreH40 : (row1 < n)) (PreH41 : (0 <= row2)) (PreH42 : (row2 < n)) (PreH43 : (row1 <> row2)) (PreH44 : (0 < scale_value)) (PreH45 : (scale_value < modulus)) (PreH46 : (0 <= factor_value)) (PreH47 : (factor_value < modulus)) (PreH48 : (0 <= (n * (n + 1 ) ))) (PreH49 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH50 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH51 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH52 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (store_Z p modulus )
  **  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((n * (n + 1 ) ) > 0) -> (retval <> 0)) ”
  &&  “ (((n * (n + 1 ) ) > 0) -> (aug <> 0)) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) restored_matrix ) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ”
  &&  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 ) ”
  &&  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_13 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z)) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) (PreH4 : ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix )))) (PreH5 : (rep_matrix result_entries_6 n (n + 1 ) restored_matrix )) (PreH6 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH17 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH20 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH26 : (inverse_scale_ptr <> 0)) (PreH27 : (inverse_factor_ptr <> 0)) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH29 : (0 <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : (0 <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH34 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH35 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH36 : ((n * (n + 1 ) ) > 0)) (PreH37 : (retval <> 0)) (PreH38 : (p <> 0)) (PreH39 : (aug <> 0)) (PreH40 : (scale <> 0)) (PreH41 : (factor <> 0)) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : (prime modulus )) (PreH45 : (0 <= row1)) (PreH46 : (row1 < n)) (PreH47 : (0 <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 <> row2)) (PreH50 : (0 < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : (0 <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : (0 <= (n * (n + 1 ) ))) (PreH55 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH56 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH58 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
|--
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((n * (n + 1 ) ) > 0) -> (retval <> 0)) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= 1) ”
  &&  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix )) ”
  &&  “ ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) restored_matrix ) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ”
  &&  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 ) ”
  &&  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (mpz_array retval (n * (n + 1 ) ) result_entries_6 )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_14 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z)) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) (PreH4 : ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix )))) (PreH5 : (rep_matrix result_entries_6 n (n + 1 ) restored_matrix )) (PreH6 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH17 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH20 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH26 : (inverse_scale_ptr <> 0)) (PreH27 : (inverse_factor_ptr <> 0)) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH29 : (0 <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : (0 <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH34 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH35 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH36 : ((n * (n + 1 ) ) > 0)) (PreH37 : (retval <> 0)) (PreH38 : (p <> 0)) (PreH39 : (aug <> 0)) (PreH40 : (scale <> 0)) (PreH41 : (factor <> 0)) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : (prime modulus )) (PreH45 : (0 <= row1)) (PreH46 : (row1 < n)) (PreH47 : (0 <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 <> row2)) (PreH50 : (0 < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : (0 <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : (0 <= (n * (n + 1 ) ))) (PreH55 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH56 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH58 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
|--
  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= 1) ”
  &&  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix )) ”
  &&  “ ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) restored_matrix ) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ”
  &&  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 ) ”
  &&  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z inverse_factor_ptr inverse_factor_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_15 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z)) (retval_2: Z) (size: Z) (capacity: Z) (limbs_ptr: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) (PreH4 : ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix )))) (PreH5 : (rep_matrix result_entries_6 n (n + 1 ) restored_matrix )) (PreH6 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH17 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH20 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH26 : (inverse_scale_ptr <> 0)) (PreH27 : (inverse_factor_ptr <> 0)) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH29 : (0 <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : (0 <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH34 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH35 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH36 : ((n * (n + 1 ) ) > 0)) (PreH37 : (retval <> 0)) (PreH38 : (p <> 0)) (PreH39 : (aug <> 0)) (PreH40 : (scale <> 0)) (PreH41 : (factor <> 0)) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : (prime modulus )) (PreH45 : (0 <= row1)) (PreH46 : (row1 < n)) (PreH47 : (0 <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 <> row2)) (PreH50 : (0 < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : (0 <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : (0 <= (n * (n + 1 ) ))) (PreH55 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH56 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH58 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((&((inverse_factor_ptr)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((inverse_factor_ptr)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&((inverse_factor_ptr)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
|--
  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= 1) ”
  &&  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix )) ”
  &&  “ ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) restored_matrix ) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ”
  &&  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 ) ”
  &&  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  ((&((inverse_factor_ptr)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((inverse_factor_ptr)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&((inverse_factor_ptr)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_16 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z)) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) (PreH4 : ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix )))) (PreH5 : (rep_matrix result_entries_6 n (n + 1 ) restored_matrix )) (PreH6 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH17 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH20 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH26 : (inverse_scale_ptr <> 0)) (PreH27 : (inverse_factor_ptr <> 0)) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH29 : (0 <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : (0 <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH34 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH35 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH36 : ((n * (n + 1 ) ) > 0)) (PreH37 : (retval <> 0)) (PreH38 : (p <> 0)) (PreH39 : (aug <> 0)) (PreH40 : (scale <> 0)) (PreH41 : (factor <> 0)) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : (prime modulus )) (PreH45 : (0 <= row1)) (PreH46 : (row1 < n)) (PreH47 : (0 <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 <> row2)) (PreH50 : (0 < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : (0 <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : (0 <= (n * (n + 1 ) ))) (PreH55 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH56 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH58 : (mat_mod modulus n (n + 1 ) original_matrix )),
  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
|--
  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= 1) ”
  &&  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix )) ”
  &&  “ ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) restored_matrix ) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ”
  &&  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 ) ”
  &&  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  (store_Z inverse_scale_ptr inverse_scale_value )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
.

Definition test_row_roundtrip_mod_gmp_partial_solve_wit_17 :=
forall (original_matrix: matrix) (original_entries: (@list Z)) (modulus: Z) (scale_value: Z) (factor_value: Z) (n: Z) (p: Z) (aug: Z) (row1: Z) (row2: Z) (scale: Z) (factor: Z) (inverse_scale_value: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) (restored_matrix: matrix) (retval: Z) (inverse_scale_ptr: Z) (inverse_factor_ptr: Z) (result_entries: (@list Z)) (result_entries_2: (@list Z)) (result_entries_3: (@list Z)) (eliminated_matrix_2: matrix) (result_entries_4: (@list Z)) (scaled_matrix_2: matrix) (result_entries_5: (@list Z)) (swapped_matrix_2: matrix) (result_entries_6: (@list Z)) (retval_2: Z) (size: Z) (capacity: Z) (limbs_ptr: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) (PreH4 : ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix )))) (PreH5 : (rep_matrix result_entries_6 n (n + 1 ) restored_matrix )) (PreH6 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 )) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 )) (PreH13 : (mat_mod modulus n (n + 1 ) scaled_matrix_2 )) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 )) (PreH17 : (mat_mod modulus n (n + 1 ) eliminated_matrix_2 )) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix )) (PreH20 : (mat_mod modulus n (n + 1 ) eliminated_matrix )) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix )) (PreH23 : (mat_mod modulus n (n + 1 ) scaled_matrix )) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1 ) swapped_matrix )) (PreH26 : (inverse_scale_ptr <> 0)) (PreH27 : (inverse_factor_ptr <> 0)) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value )) (PreH29 : (0 <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : (0 <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0)) (PreH34 : ((factor_value = 0) -> (inverse_factor_value = 0))) (PreH35 : ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value )))) (PreH36 : ((n * (n + 1 ) ) > 0)) (PreH37 : (retval <> 0)) (PreH38 : (p <> 0)) (PreH39 : (aug <> 0)) (PreH40 : (scale <> 0)) (PreH41 : (factor <> 0)) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : (prime modulus )) (PreH45 : (0 <= row1)) (PreH46 : (row1 < n)) (PreH47 : (0 <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 <> row2)) (PreH50 : (0 < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : (0 <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : (0 <= (n * (n + 1 ) ))) (PreH55 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH56 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH58 : (mat_mod modulus n (n + 1 ) original_matrix )),
  ((&((inverse_scale_ptr)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((inverse_scale_ptr)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&((inverse_scale_ptr)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
|--
  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= 1) ”
  &&  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1 ) restored_matrix original_matrix )) ”
  &&  “ ((retval_2 = 0) -> ~((matrix_eq_on n (n + 1 ) restored_matrix original_matrix ))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) restored_matrix ) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ”
  &&  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries_6 n (n + 1 ) swapped_matrix_2 ) ”
  &&  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  “ (rep_matrix result_entries_5 n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix_2 ) ”
  &&  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  “ (rep_matrix result_entries_4 n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix_2 ) ”
  &&  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ”
  &&  “ (rep_matrix result_entries_3 n (n + 1 ) eliminated_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) eliminated_matrix ) ”
  &&  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ”
  &&  “ (rep_matrix result_entries_2 n (n + 1 ) scaled_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) scaled_matrix ) ”
  &&  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ”
  &&  “ (rep_matrix result_entries n (n + 1 ) swapped_matrix ) ”
  &&  “ (inverse_scale_ptr <> 0) ”
  &&  “ (inverse_factor_ptr <> 0) ”
  &&  “ (mod_inverse_spec modulus scale_value inverse_scale_value ) ”
  &&  “ (0 <= inverse_scale_value) ”
  &&  “ (inverse_scale_value < modulus) ”
  &&  “ (0 <= inverse_factor_value) ”
  &&  “ (inverse_factor_value < modulus) ”
  &&  “ (((factor_value + inverse_factor_value ) % ( modulus ) ) = 0) ”
  &&  “ ((factor_value = 0) -> (inverse_factor_value = 0)) ”
  &&  “ ((factor_value <> 0) -> (inverse_factor_value = (modulus - factor_value ))) ”
  &&  “ ((n * (n + 1 ) ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (scale <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (prime modulus ) ”
  &&  “ (0 <= row1) ”
  &&  “ (row1 < n) ”
  &&  “ (0 <= row2) ”
  &&  “ (row2 < n) ”
  &&  “ (row1 <> row2) ”
  &&  “ (0 < scale_value) ”
  &&  “ (scale_value < modulus) ”
  &&  “ (0 <= factor_value) ”
  &&  “ (factor_value < modulus) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  ((&((inverse_scale_ptr)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((inverse_scale_ptr)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&((inverse_scale_ptr)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z factor factor_value )
  **  (store_Z scale scale_value )
.

Definition test_row_roundtrip_mod_gmp_which_implies_wit_1 :=
forall (original_matrix: matrix) (modulus: Z) (row1: Z) (row2: Z) (inverse_factor_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) ,
  TT && emp 
|--
  EX (after_inverse_elimination_matrix: matrix) ,
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  emp
.

Definition test_row_roundtrip_mod_gmp_which_implies_wit_2 :=
forall (original_matrix: matrix) (modulus: Z) (row1: Z) (inverse_scale_value: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) ,
  TT && emp 
|--
  EX (after_inverse_scale_matrix: matrix) ,
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  emp
.

Definition test_row_roundtrip_mod_gmp_which_implies_wit_3 :=
forall (original_matrix: matrix) (row1: Z) (row2: Z) (swapped_matrix: matrix) (scaled_matrix: matrix) (eliminated_matrix: matrix) (after_inverse_elimination_matrix: matrix) (after_inverse_scale_matrix: matrix) ,
  TT && emp 
|--
  EX (restored_matrix: matrix) ,
  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ”
  &&  emp
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_test_row_roundtrip_mod_gmp_safety_wit_1 : test_row_roundtrip_mod_gmp_safety_wit_1.
Axiom proof_of_test_row_roundtrip_mod_gmp_safety_wit_2 : test_row_roundtrip_mod_gmp_safety_wit_2.
Axiom proof_of_test_row_roundtrip_mod_gmp_safety_wit_3 : test_row_roundtrip_mod_gmp_safety_wit_3.
Axiom proof_of_test_row_roundtrip_mod_gmp_safety_wit_4 : test_row_roundtrip_mod_gmp_safety_wit_4.
Axiom proof_of_test_row_roundtrip_mod_gmp_safety_wit_5 : test_row_roundtrip_mod_gmp_safety_wit_5.
Axiom proof_of_test_row_roundtrip_mod_gmp_safety_wit_6 : test_row_roundtrip_mod_gmp_safety_wit_6.
Axiom proof_of_test_row_roundtrip_mod_gmp_safety_wit_7 : test_row_roundtrip_mod_gmp_safety_wit_7.
Axiom proof_of_test_row_roundtrip_mod_gmp_return_wit_1 : test_row_roundtrip_mod_gmp_return_wit_1.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_1 : test_row_roundtrip_mod_gmp_partial_solve_wit_1.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure : test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2 : test_row_roundtrip_mod_gmp_partial_solve_wit_2.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_3 : test_row_roundtrip_mod_gmp_partial_solve_wit_3.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure : test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_4 : test_row_roundtrip_mod_gmp_partial_solve_wit_4.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_5 : test_row_roundtrip_mod_gmp_partial_solve_wit_5.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_6 : test_row_roundtrip_mod_gmp_partial_solve_wit_6.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_7 : test_row_roundtrip_mod_gmp_partial_solve_wit_7.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure : test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8 : test_row_roundtrip_mod_gmp_partial_solve_wit_8.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_9 : test_row_roundtrip_mod_gmp_partial_solve_wit_9.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_10 : test_row_roundtrip_mod_gmp_partial_solve_wit_10.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_11 : test_row_roundtrip_mod_gmp_partial_solve_wit_11.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_12 : test_row_roundtrip_mod_gmp_partial_solve_wit_12.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_13 : test_row_roundtrip_mod_gmp_partial_solve_wit_13.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_14 : test_row_roundtrip_mod_gmp_partial_solve_wit_14.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_15 : test_row_roundtrip_mod_gmp_partial_solve_wit_15.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_16 : test_row_roundtrip_mod_gmp_partial_solve_wit_16.
Axiom proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_17 : test_row_roundtrip_mod_gmp_partial_solve_wit_17.
Axiom proof_of_test_row_roundtrip_mod_gmp_which_implies_wit_1 : test_row_roundtrip_mod_gmp_which_implies_wit_1.
Axiom proof_of_test_row_roundtrip_mod_gmp_which_implies_wit_2 : test_row_roundtrip_mod_gmp_which_implies_wit_2.
Axiom proof_of_test_row_roundtrip_mod_gmp_which_implies_wit_3 : test_row_roundtrip_mod_gmp_which_implies_wit_3.

End VC_Correct.
