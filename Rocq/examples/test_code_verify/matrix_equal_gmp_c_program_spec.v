From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.test_code_verify Require Export matrix_equal_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.matrix_equal_gmp_lib.
Module Export ProgramPredicates := matrix_equal_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End mpz_cmp.
Module matrix_equal_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End matrix_equal_gmp.
End Specs.

Module FnPtrSpec.
Module mpz_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_cmp" ) ) Specs.mpz_cmp.default.
End WithCEnv.
End mpz_cmp.
Module matrix_equal_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "matrix_equal_gmp" ) ) Specs.matrix_equal_gmp.default.
End WithCEnv.
End matrix_equal_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv matrix_equal_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
