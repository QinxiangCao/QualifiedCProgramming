From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.test_code_verify Require Export test_gauss_solution_mod_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_lib.
Module Export ProgramPredicates := test_gauss_solution_mod_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module gauss_solve_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End gauss_solve_mod_gmp.
Module test_gauss_solution_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End test_gauss_solution_mod_gmp.
Module free_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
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
Module check_solution_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End check_solution_mod_gmp.
Module copy_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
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
Module create_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End create_matrix_gmp.
End Specs.

Module FnPtrSpec.
Module gauss_solve_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "gauss_solve_mod_gmp" ) ) Specs.gauss_solve_mod_gmp.low_level_spec.
End WithCEnv.
End gauss_solve_mod_gmp.
Module test_gauss_solution_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "test_gauss_solution_mod_gmp" ) ) Specs.test_gauss_solution_mod_gmp.default.
End WithCEnv.
End test_gauss_solution_mod_gmp.
Module free_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_matrix_gmp" ) ) Specs.free_matrix_gmp.default.
End WithCEnv.
End free_matrix_gmp.
Module check_solution_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "check_solution_mod_gmp" ) ) Specs.check_solution_mod_gmp.default.
End WithCEnv.
End check_solution_mod_gmp.
Module copy_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_matrix_gmp" ) ) Specs.copy_matrix_gmp.default.
End WithCEnv.
End copy_matrix_gmp.
Module create_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_matrix_gmp" ) ) Specs.create_matrix_gmp.default.
End WithCEnv.
End create_matrix_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv test_gauss_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
