From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.test_code_verify Require Export test_row_roundtrip_mod_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_lib.
Module Export ProgramPredicates := test_row_roundtrip_mod_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module row_elim_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End row_elim_mod_gmp.
Module row_scale_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End row_scale_mod_gmp.
Module row_swap_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End row_swap_mod_gmp.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (value: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  ((store_Z x value )))
  (fun x (_ : unit) =>
  (EX (size: Z)  (capacity: Z)  (limbs_ptr: Z) ,
  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)))
  F.
End WithCEnv.
End mpz_clear.
Module free_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (capacity: Z),
ALL (limbs_ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_mpz_struct.
Module test_row_roundtrip_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End test_row_roundtrip_mod_gmp.
Module free_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End free_matrix_gmp.
Module create_inverse_coefficients_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End create_inverse_coefficients_gmp.
Module matrix_equal_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End matrix_equal_gmp.
Module copy_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End copy_matrix_gmp.
End Specs.

Module FnPtrSpec.
Module row_elim_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_elim_mod_gmp" ) ) Specs.row_elim_mod_gmp.low_level_spec.
End WithCEnv.
End row_elim_mod_gmp.
Module row_scale_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_scale_mod_gmp" ) ) Specs.row_scale_mod_gmp.low_level_spec.
End WithCEnv.
End row_scale_mod_gmp.
Module row_swap_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_swap_mod_gmp" ) ) Specs.row_swap_mod_gmp.low_level_spec.
End WithCEnv.
End row_swap_mod_gmp.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End WithCEnv.
End mpz_clear.
Module free_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End WithCEnv.
End free_mpz_struct.
Module test_row_roundtrip_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "test_row_roundtrip_mod_gmp" ) ) Specs.test_row_roundtrip_mod_gmp.default.
End WithCEnv.
End test_row_roundtrip_mod_gmp.
Module free_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_matrix_gmp" ) ) Specs.free_matrix_gmp.default.
End WithCEnv.
End free_matrix_gmp.
Module create_inverse_coefficients_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_inverse_coefficients_gmp" ) ) Specs.create_inverse_coefficients_gmp.default.
End WithCEnv.
End create_inverse_coefficients_gmp.
Module matrix_equal_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "matrix_equal_gmp" ) ) Specs.matrix_equal_gmp.default.
End WithCEnv.
End matrix_equal_gmp.
Module copy_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_matrix_gmp" ) ) Specs.copy_matrix_gmp.default.
End WithCEnv.
End copy_matrix_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_row_roundtrip_mod_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
