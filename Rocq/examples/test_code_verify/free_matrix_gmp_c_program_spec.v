From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.test_code_verify Require Export free_matrix_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.free_matrix_gmp_lib.
Module Export ProgramPredicates := free_matrix_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  ((store_Z x z )))
  (fun x (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End WithCEnv.
End mpz_clear.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition mpz_headers : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (count: Z),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (“ (ptr <> 0) ”
  &&  “ (0 < count) ”
  &&  (mpz_raw_range ptr 0 count )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module free_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([i32; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rows), ((_ as cols), (_ as matrix))) =>
  (“ (0 <= rows) ”
  &&  “ (rows <= INT_MAX) ”
  &&  “ (0 <= cols) ”
  &&  “ (cols <= INT_MAX) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (((rows * cols ) > 0) -> (matrix <> 0)) ”
  &&  (mpz_array matrix (rows * cols ) l )))
  (fun '((_ as rows), ((_ as cols), (_ as matrix))) (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_matrix_gmp.
End Specs.

Module FnPtrSpec.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End WithCEnv.
End mpz_clear.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition mpz_headers : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.mpz_headers.
End WithCEnv.
End free.
Module free_matrix_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_matrix_gmp" ) ) Specs.free_matrix_gmp.default.
End WithCEnv.
End free_matrix_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv free_matrix_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
