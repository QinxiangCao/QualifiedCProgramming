From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.gmp.ge Require Export rank_mod_gmp_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Module Export ProgramPredicates := rank_mod_gmp_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module rank_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (M0: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"], i32)%ctype
  (fun '((_ as n), ((_ as p), (_ as aug))) =>
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (2 <= zp) ”
  &&  “ (prime zp ) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M0 ) ”
  &&  “ (mat_mod zp n (n + 1 ) M0 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), (_ as aug))) retval =>
  (EX (M2: matrix)  (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) M2 ) ”
  &&  “ (rank_mod_success zp n M0 retval M2 ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End WithCEnv.
End rank_mod_gmp.
Module row_elim_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
ALL (zfactor: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as pivot), ((_ as target), (_ as factor)))))) =>
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (factor <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < n) ”
  &&  “ (0 <= target) ”
  &&  “ (target < n) ”
  &&  “ (pivot <> target) ”
  &&  “ (0 <= zfactor) ”
  &&  “ (zfactor < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as pivot), ((_ as target), (_ as factor)))))) (_ : unit) =>
  (EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_elim_mod (zp) (M) (pivot) (target) (zfactor)) ) ”
  &&  (store_Z p zp )
  **  (store_Z factor zfactor )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End WithCEnv.
End row_elim_mod_gmp.
Module row_scale_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
ALL (zinv: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row), (_ as inv))))) =>
  (“ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as row), (_ as inv))))) (_ : unit) =>
  (EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End WithCEnv.
End row_scale_mod_gmp.
Module col_swap_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as c1), (_ as c2))))) =>
  (“ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= c1) ”
  &&  “ (c1 < n) ”
  &&  “ (0 <= c2) ”
  &&  “ (c2 < n) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as c1), (_ as c2))))) (_ : unit) =>
  (EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_col_swap (M) (c1) (c2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End WithCEnv.
End col_swap_mod_gmp.
Module row_swap_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype :=
  fun F =>
ALL (M: matrix),
ALL (l: (@list Z)),
ALL (zp: Z),
HoareFun ([i32;  * struct "__mpz_struct";  * struct "__mpz_struct"; i32; i32], void)%ctype
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as r1), (_ as r2))))) =>
  (“ (aug <> 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= r1) ”
  &&  “ (r1 < n) ”
  &&  “ (0 <= r2) ”
  &&  “ (r2 < n) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l )))
  (fun '((_ as n), ((_ as p), ((_ as aug), ((_ as r1), (_ as r2))))) (_ : unit) =>
  (EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_swap (M) (r1) (r2)) ) ”
  &&  (store_Z p zp )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )))
  F.
End WithCEnv.
End row_swap_mod_gmp.
Module mod_inv_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (za: Z),
ALL (zp: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as p))) =>
  (“ (r <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (prime zp ) ”
  &&  “ (0 < za) ”
  &&  “ (za < zp) ”
  &&  (store_Z r old )
  **  (store_Z a za )
  **  (store_Z p zp )))
  (fun '((_ as r), ((_ as a), (_ as p))) (_ : unit) =>
  (EX (inv: Z) ,
  “ (mod_inverse_spec zp za inv ) ”
  &&  (store_Z r inv )
  **  (store_Z a za )
  **  (store_Z p zp )))
  F.
End WithCEnv.
End mod_inv_gmp.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], i32)%ctype
  (fun u =>
  ((store_Z u n )))
  (fun u retval =>
(orp
  (“ (n < 0) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z u n ))
(orp
  (“ (n = 0) ”
  &&  “ (retval = 0) ”
  &&  (store_Z u n ))
  (“ (n > 0) ”
  &&  “ (retval = 1) ”
  &&  (store_Z u n )))))
  F.
End WithCEnv.
End mpz_sgn.
Module mpz_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  ((store_Z rop old )
  **  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  ((store_Z rop z )
  **  (store_Z op z )))
  F.
End WithCEnv.
End mpz_set.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun r =>
  ((store_Z r n )))
  (fun r (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (r) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End WithCEnv.
End mpz_clear.
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition abs : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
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
Module free_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((RE_const (x) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_mpz_struct.
Module malloc_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "__mpz_struct"))) ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End WithCEnv.
End malloc_mpz_struct.
End Specs.

Module FnPtrSpec.
Module rank_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "rank_mod_gmp" ) ) Specs.rank_mod_gmp.low_level_spec.
End WithCEnv.
End rank_mod_gmp.
Module row_elim_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_elim_mod_gmp" ) ) Specs.row_elim_mod_gmp.low_level_spec.
End WithCEnv.
End row_elim_mod_gmp.
Module row_scale_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_scale_mod_gmp" ) ) Specs.row_scale_mod_gmp.low_level_spec.
End WithCEnv.
End row_scale_mod_gmp.
Module col_swap_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "col_swap_mod_gmp" ) ) Specs.col_swap_mod_gmp.low_level_spec.
End WithCEnv.
End col_swap_mod_gmp.
Module row_swap_mod_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_swap_mod_gmp" ) ) Specs.row_swap_mod_gmp.low_level_spec.
End WithCEnv.
End row_swap_mod_gmp.
Module mod_inv_gmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_inv_gmp" ) ) Specs.mod_inv_gmp.low_level_spec.
End WithCEnv.
End mod_inv_gmp.
Module mpz_sgn.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End WithCEnv.
End mpz_sgn.
Module mpz_set.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End WithCEnv.
End mpz_set.
Module mpz_clear.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End WithCEnv.
End mpz_clear.
Module mpz_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition abs : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.abs.
End WithCEnv.
End mpz_init.
Module free_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End WithCEnv.
End free_mpz_struct.
Module malloc_mpz_struct.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End WithCEnv.
End malloc_mpz_struct.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutgmp_div_inverse : @RecordLayoutgmp_div_inverse CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayout__mpz_struct : @RecordLayout__mpz_struct CEnv rank_mod_gmp_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
