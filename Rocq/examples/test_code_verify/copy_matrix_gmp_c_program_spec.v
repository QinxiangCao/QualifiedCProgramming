From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.test_code_verify Require Export copy_matrix_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.copy_matrix_gmp_lib.
Module Export ProgramPredicates := copy_matrix_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_init_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), (_ as x)) =>
  (((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z x z )))
  (fun '((_ as r), (_ as x)) (_ : unit) =>
  ((store_Z r z )
  **  (store_Z x z )))
  F.
End WithCEnv.
End mpz_init_set.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition mpz_headers : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 < size) ”
  &&  “ (size <= UINT_MAX) ”
  &&  “ ((size % ( mpz_sizeof ) ) = 0) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (mpz_raw_range retval 0 (size ÷ mpz_sizeof ) )))
  F.
End WithCEnv.
End malloc.
Module copy_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * struct "__mpz_struct"],  * struct "__mpz_struct")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (r: Z),
ALL (c: Z),
ALL (s: Z),
HoareFun ([i32; i32;  * struct "__mpz_struct"],  * struct "__mpz_struct")%ctype
  (fun '((_ as rows), ((_ as cols), (_ as source))) =>
(orp
  (“ (rows = r) ”
  &&  “ (cols = c) ”
  &&  “ (source = s) ”
  &&  “ (0 <= rows) ”
  &&  “ (rows <= INT_MAX) ”
  &&  “ (0 <= cols) ”
  &&  “ (cols <= INT_MAX) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((rows * cols ) = 0) ”
  &&  (mpz_array source (rows * cols ) l ))
  (“ (rows = r) ”
  &&  “ (cols = c) ”
  &&  “ (source = s) ”
  &&  “ (0 <= rows) ”
  &&  “ (rows <= INT_MAX) ”
  &&  “ (0 <= cols) ”
  &&  “ (cols <= INT_MAX) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (source <> 0) ”
  &&  (mpz_array source (rows * cols ) l ))))
  (fun '((_ as rows), ((_ as cols), (_ as source))) retval =>
(orp
  (“ ((r * c ) > 0) ”
  &&  “ (retval <> 0) ”
  &&  (mpz_array s (r * c ) l )
  **  (mpz_array retval (r * c ) l ))
  (“ ((r * c ) = 0) ”
  &&  “ (retval = 0) ”
  &&  (mpz_array s (r * c ) l )
  **  (mpz_array retval (r * c ) l ))))
  F.
End WithCEnv.
End copy_matrix_gmp.
End Specs.

Module FnPtrSpec.
Module mpz_init_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init_set" ) ) Specs.mpz_init_set.default.
End WithCEnv.
End mpz_init_set.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition mpz_headers : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.mpz_headers.
End WithCEnv.
End malloc.
Module copy_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_matrix_gmp" ) ) Specs.copy_matrix_gmp.default.
End WithCEnv.
End copy_matrix_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv copy_matrix_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
