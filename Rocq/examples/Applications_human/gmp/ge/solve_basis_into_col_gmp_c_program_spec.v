From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.ge Require Export solve_basis_into_col_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Module Export ProgramPredicates := solve_basis_into_col_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solve_basis_into_col_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (A: matrix),
ALL (B: matrix),
ALL (la: (@list Z)),
ALL (linv: (@list Z)),
ALL (laug: (@list Z)),
ALL (lx: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as col), ((_ as inv), ((_ as aug), (_ as x))))))) =>
  (“ (a <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> inv) ”
  &&  “ (a <> aug) ”
  &&  “ (a <> x) ”
  &&  “ (inv <> aug) ”
  &&  “ (inv <> x) ”
  &&  “ (aug <> x) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  “ (partial_rep_matrix_cols linv n col B ) ”
  &&  “ (inverse_cols_prefix_spec zp n A B col ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )))
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as col), ((_ as inv), ((_ as aug), (_ as x))))))) retval =>
(orp
  (EX (linv2: (@list Z))  (laug2: (@list Z))  (lx2: (@list Z)) ,
  “ (retval = 0) ”
  &&  “ (partial_rep_matrix_cols linv2 n col B ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 ))
  (EX (linv2_2: (@list Z))  (laug2_2: (@list Z))  (lx2_2: (@list Z))  (Inv2: matrix) ,
  “ (retval = 1) ”
  &&  “ (partial_rep_matrix_cols linv2_2 n (col + 1 ) Inv2 ) ”
  &&  “ (inverse_cols_prefix_spec zp n A Inv2 (col + 1 ) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2_2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2_2 )
  **  (mpz_array x n lx2_2 ))))
  F.
End WithCEnv.
End solve_basis_into_col_gmp.
Module copy_vector_to_col_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (B: matrix),
ALL (X: vector),
ALL (linv: (@list Z)),
ALL (lx: (@list Z)),
HoareFun ([i32;  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as x), ((_ as col), (_ as inv)))) =>
  (“ (x <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (x <> inv) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_vector lx n X ) ”
  &&  “ (partial_rep_matrix_cols linv n col B ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv )))
  (fun '((_ as n), ((_ as x), ((_ as col), (_ as inv)))) (_ : unit) =>
  (EX (linv2: (@list Z)) ,
  “ (partial_rep_matrix_cols linv2 n (col + 1 ) (matrix_set_col (B) (col) (X)) ) ”
  &&  (mpz_array x n lx )
  **  (mpz_array inv (n * n ) linv2 )))
  F.
End WithCEnv.
End copy_vector_to_col_gmp.
Module gauss_solve_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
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
Module build_aug_basis_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (A: matrix),
ALL (la: (@list Z)),
ALL (laug: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as col), (_ as aug))))) =>
  (“ (a <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (a <> aug) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (0 <= (n * n )) ”
  &&  “ ((n * n ) <= INT_MAX) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= col) ”
  &&  “ (col < n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug )))
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as col), (_ as aug))))) (_ : unit) =>
  (EX (laug2: (@list Z)) ,
  “ (rep_matrix laug2 n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_aug_basis (n) (A) (col)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )))
  F.
End WithCEnv.
End build_aug_basis_gmp.
End Specs.

Module FnPtrSpec.
Module solve_basis_into_col_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "solve_basis_into_col_gmp" ) ) Specs.solve_basis_into_col_gmp.low_level_spec.
End WithCEnv.
End solve_basis_into_col_gmp.
Module copy_vector_to_col_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "copy_vector_to_col_gmp" ) ) Specs.copy_vector_to_col_gmp.low_level_spec.
End WithCEnv.
End copy_vector_to_col_gmp.
Module gauss_solve_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "gauss_solve_mod_gmp" ) ) Specs.gauss_solve_mod_gmp.low_level_spec.
End WithCEnv.
End gauss_solve_mod_gmp.
Module build_aug_basis_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "build_aug_basis_gmp" ) ) Specs.build_aug_basis_gmp.low_level_spec.
End WithCEnv.
End build_aug_basis_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv solve_basis_into_col_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
