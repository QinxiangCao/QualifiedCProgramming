From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.ge Require Export build_inverse_cols_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Module Export ProgramPredicates := build_inverse_cols_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module build_inverse_cols_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (A: matrix),
ALL (la: (@list Z)),
ALL (linv: (@list Z)),
ALL (laug: (@list Z)),
ALL (lx: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as inv), ((_ as aug), (_ as x)))))) =>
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
  &&  “ (((@Zlength Z) (linv)) = (n * n )) ”
  &&  “ (((@Zlength Z) (lx)) = n) ”
  &&  “ (rep_matrix la n n A ) ”
  &&  “ (mat_mod zp n n A ) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv )
  **  (mpz_array aug (n * (n + 1 ) ) laug )
  **  (mpz_array x n lx )))
  (fun '((_ as n), ((_ as p), ((_ as a), ((_ as inv), ((_ as aug), (_ as x)))))) retval =>
  (EX (linv2: (@list Z))  (laug2: (@list Z))  (lx2: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) -> exists (Bres : matrix), ((rep_matrix linv2 n n Bres ) /\ (matrix_inverse_success zp n A Bres ))) ”
  &&  (store_Z p zp )
  **  (mpz_array a (n * n ) la )
  **  (mpz_array inv (n * n ) linv2 )
  **  (mpz_array aug (n * (n + 1 ) ) laug2 )
  **  (mpz_array x n lx2 )))
  F.
End WithCEnv.
End build_inverse_cols_gmp.
Module solve_basis_into_col_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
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
End Specs.

Module FnPtrSpec.
Module build_inverse_cols_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "build_inverse_cols_gmp" ) ) Specs.build_inverse_cols_gmp.low_level_spec.
End WithCEnv.
End build_inverse_cols_gmp.
Module solve_basis_into_col_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "solve_basis_into_col_gmp" ) ) Specs.solve_basis_into_col_gmp.low_level_spec.
End WithCEnv.
End solve_basis_into_col_gmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv build_inverse_cols_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
