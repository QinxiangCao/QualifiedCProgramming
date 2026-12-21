From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.test_code_verify Require Export create_matrix_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.create_matrix_gmp_lib.
Module Export ProgramPredicates := create_matrix_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun x (_ : unit) =>
  ((store_Z x 0 )))
  F.
End WithCEnv.
End mpz_init.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition mpz_headers : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 < mpz_sizeof) ”
  &&  “ (0 < size) ”
  &&  “ (size <= UINT_MAX) ”
  &&  “ ((size % ( mpz_sizeof ) ) = 0) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (mpz_raw_range retval 0 (size ÷ mpz_sizeof ) )))
  F.
End WithCEnv.
End malloc.
Module create_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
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
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.default.
End WithCEnv.
End mpz_init.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition mpz_headers : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.mpz_headers.
End WithCEnv.
End malloc.
Module create_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_matrix_gmp" ) ) Specs.create_matrix_gmp.default.
End WithCEnv.
End create_matrix_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv create_matrix_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
