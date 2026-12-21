From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.test_code_verify Require Export check_solution_mod_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.check_solution_mod_gmp_lib.
Module Export ProgramPredicates := check_solution_mod_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module mod_norm_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (input_value: Z),
ALL (modulus: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as result), ((_ as value), (_ as p))) =>
  (“ (result <> 0) ”
  &&  “ (modulus > 0) ”
  &&  (store_Z result old )
  **  (store_Z value input_value )
  **  (store_Z p modulus )))
  (fun '((_ as result), ((_ as value), (_ as p))) (_ : unit) =>
  (EX (normalized_value: Z) ,
  “ (mod_norm_spec modulus input_value normalized_value ) ”
  &&  (store_Z result normalized_value )
  **  (store_Z value input_value )
  **  (store_Z p modulus )))
  F.
End WithCEnv.
End mod_norm_gmp.
Module mpz_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (left_value: Z),
ALL (right_value: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  ((store_Z a left_value )
  **  (store_Z b right_value )))
  (fun '((_ as a), (_ as b)) retval =>
(orp
  (“ (left_value < right_value) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z a left_value )
  **  (store_Z b right_value ))
(orp
  (“ (left_value = right_value) ”
  &&  “ (retval = 0) ”
  &&  (store_Z a left_value )
  **  (store_Z b right_value ))
  (“ (left_value > right_value) ”
  &&  “ (retval = 1) ”
  &&  (store_Z a left_value )
  **  (store_Z b right_value )))))
  F.
End WithCEnv.
End mpz_cmp.
Module mpz_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (left_value: Z),
ALL (right_value: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as result), ((_ as a), (_ as b))) =>
  (“ (result = a) ”
  &&  (store_Z a left_value )
  **  (store_Z b right_value )))
  (fun '((_ as result), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (left_value + right_value ) )
  **  (store_Z b right_value )))
  F.
End WithCEnv.
End mpz_add.
Module mpz_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (left_value: Z),
ALL (right_value: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as result), ((_ as a), (_ as b))) =>
  ((store_Z result old )
  **  (store_Z a left_value )
  **  (store_Z b right_value )))
  (fun '((_ as result), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z result (left_value * right_value ) )
  **  (store_Z a left_value )
  **  (store_Z b right_value )))
  F.
End WithCEnv.
End mpz_mul.
Module mpz_set_ui.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; u32], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (value_value: Z),
HoareFun ([ * struct "__mpz_struct"; u32], void)%ctype
  (fun '((_ as result), (_ as value)) =>
  (“ (value = value_value) ”
  &&  “ (0 <= value_value) ”
  &&  (store_Z result old )))
  (fun '((_ as result), (_ as value)) (_ : unit) =>
  ((store_Z result value_value )))
  F.
End WithCEnv.
End mpz_set_ui.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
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
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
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
Module check_solution_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype :=
  fun F =>
ALL (original_matrix: matrix),
ALL (solution: vector),
ALL (original_entries: (@list Z)),
ALL (solution_entries: (@list Z)),
ALL (modulus: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], cbool)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), (_ as x)))) =>
  (“ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )))
  (fun '((_ as n), ((_ as p), ((_ as aug), (_ as x)))) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (aug_solution_mod modulus n original_matrix solution ) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries ))
  (“ (retval = 0) ”
  &&  “ ~((aug_solution_mod modulus n original_matrix solution )) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries ))))
  F.
End WithCEnv.
End check_solution_mod_gmp.
End Specs.

Module FnPtrSpec.
Module mod_norm_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_norm_gmp" ) ) Specs.mod_norm_gmp.low_level_spec.
End WithCEnv.
End mod_norm_gmp.
Module mpz_cmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_cmp" ) ) Specs.mpz_cmp.neq.
End WithCEnv.
End mpz_cmp.
Module mpz_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_add" ) ) Specs.mpz_add.r_eq_a.
End WithCEnv.
End mpz_add.
Module mpz_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_mul" ) ) Specs.mpz_mul.default.
End WithCEnv.
End mpz_mul.
Module mpz_set_ui.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_set_ui" ) ) Specs.mpz_set_ui.default.
End WithCEnv.
End mpz_set_ui.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End WithCEnv.
End mpz_clear.
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.default.
End WithCEnv.
End mpz_init.
Module check_solution_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "check_solution_mod_gmp" ) ) Specs.check_solution_mod_gmp.default.
End WithCEnv.
End check_solution_mod_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv check_solution_mod_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
