From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.

Module Specs.
Module row_scale_mod_gmp.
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
End row_scale_mod_gmp.
Module mod_norm_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (zx: Z),
ALL (zp: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as x), (_ as p))) =>
  (“ (r <> 0) ”
  &&  “ (zp > 0) ”
  &&  (store_Z r old )
  **  (store_Z x zx )
  **  (store_Z p zp )))
  (fun '((_ as r), ((_ as x), (_ as p))) (_ : unit) =>
  (EX (out: Z) ,
  “ (mod_norm_spec zp zx out ) ”
  &&  (store_Z r out )
  **  (store_Z x zx )
  **  (store_Z p zp )))
  F.
End mod_norm_gmp.
Module mpz_mul.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z1: Z),
ALL (z2: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), ((_ as op1), (_ as op2))) =>
  ((store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  (fun '((_ as rop), ((_ as op1), (_ as op2))) (_ : unit) =>
  ((store_Z rop (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  F.
End mpz_mul.
Module mpz_clear.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun r =>
  ((store_Z r n )))
  (fun r (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End mpz_clear.
Module mpz_init.
Definition abs : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun x (_ : unit) =>
  ((store_Z x 0 )))
  F.
End mpz_init.
Module free_mpz_struct.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End malloc_mpz_struct.
End Specs.

Module FnPtrSpec.
Module row_scale_mod_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "row_scale_mod_gmp" ) ) Specs.row_scale_mod_gmp.low_level_spec.
End row_scale_mod_gmp.
Module mod_norm_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_norm_gmp" ) ) Specs.mod_norm_gmp.low_level_spec.
End mod_norm_gmp.
Module mpz_mul.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_mul" ) ) Specs.mpz_mul.neq.
End mpz_mul.
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module mpz_init.
Definition abs : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.abs.
End mpz_init.
Module free_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End malloc_mpz_struct.
End FnPtrSpec.

(*----- Function row_scale_mod_gmp -----*)

Definition row_scale_mod_gmp_safety_wit_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= zinv)) (PreH12 : (zinv < zp)) (PreH13 : (rep_matrix l n (n + 1 ) M )) (PreH14 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition row_scale_mod_gmp_safety_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= zinv)) (PreH12 : (zinv < zp)) (PreH13 : (rep_matrix l n (n + 1 ) M )) (PreH14 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition row_scale_mod_gmp_safety_wit_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= zinv)) (PreH12 : (zinv < zp)) (PreH13 : (rep_matrix l n (n + 1 ) M )) (PreH14 : (mat_mod zp n (n + 1 ) M )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition row_scale_mod_gmp_safety_wit_4 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ False ”
.

Definition row_scale_mod_gmp_safety_wit_5 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((row * cols ) + j )) ”
.

Definition row_scale_mod_gmp_safety_wit_6 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ ((row * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row * cols )) ”
.

Definition row_scale_mod_gmp_safety_wit_7 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) out )) (PreH2 : (j < cols)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= row)) (PreH15 : (row < n)) (PreH16 : (0 <= zinv)) (PreH17 : (zinv < zp)) (PreH18 : (0 <= j)) (PreH19 : (j <= cols)) (PreH20 : (0 <= ((row * cols ) + j ))) (PreH21 : (((row * cols ) + j ) < (n * cols ))) (PreH22 : (INT_MIN <= (row * cols ))) (PreH23 : ((row * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((row * cols ) + j ))) (PreH25 : (((row * cols ) + j ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((row * cols ) + j )) (out) (lcur)) )
  **  (store_Z v (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition row_scale_mod_gmp_safety_wit_8 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) out )) (PreH2 : (j < cols)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= row)) (PreH15 : (row < n)) (PreH16 : (0 <= zinv)) (PreH17 : (zinv < zp)) (PreH18 : (0 <= j)) (PreH19 : (j <= cols)) (PreH20 : (0 <= ((row * cols ) + j ))) (PreH21 : (((row * cols ) + j ) < (n * cols ))) (PreH22 : (INT_MIN <= (row * cols ))) (PreH23 : ((row * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((row * cols ) + j ))) (PreH25 : (((row * cols ) + j ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((row * cols ) + j )) (out) (lcur)) )
  **  (store_Z v (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition row_scale_mod_gmp_entail_wit_1 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  (store_Z retval 0 )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  EX (lcur: (@list Z))  (tv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (0 <= ((row * (n + 1 ) ) + 0 )) ”
  &&  “ (((row * (n + 1 ) ) + 0 ) < (n * (n + 1 ) )) ”
  &&  “ (INT_MIN <= (row * (n + 1 ) )) ”
  &&  “ ((row * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * (n + 1 ) ) + 0 )) ”
  &&  “ (((row * (n + 1 ) ) + 0 ) <= INT_MAX) ”
  &&  “ (rep_matrix l n (n + 1 ) M ) ”
  &&  “ (mat_mod zp n (n + 1 ) M ) ”
  &&  “ (row_scale_prefix lcur n (n + 1 ) M zp row zinv 0 ) ”
  &&  (store_Z retval tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) lcur )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  TT && emp 
|--
  “ (row_scale_prefix l n (n + 1 ) M zp row zinv 0 ) ”
  &&  “ (((row * (n + 1 ) ) + 0 ) < (n * (n + 1 ) )) ”
  &&  emp
).

Definition row_scale_mod_gmp_entail_wit_1_split_goal_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  (row_scale_prefix l n (n + 1 ) M zp row zinv 0 )
.

Definition row_scale_mod_gmp_entail_wit_1_split_goal_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  (((row * (n + 1 ) ) + 0 ) < (n * (n + 1 ) ))
.

Definition row_scale_mod_gmp_entail_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (out: Z)  (PreH1 : (mod_norm_spec zp (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) out )) (PreH2 : (j < cols)) (PreH3 : (aug <> 0)) (PreH4 : (p <> 0)) (PreH5 : (inv <> 0)) (PreH6 : (v <> 0)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (cols = (n + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n <= 256)) (PreH11 : (zp > 0)) (PreH12 : (0 <= (n * cols ))) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (0 <= row)) (PreH15 : (row < n)) (PreH16 : (0 <= zinv)) (PreH17 : (zinv < zp)) (PreH18 : (0 <= j)) (PreH19 : (j <= cols)) (PreH20 : (0 <= ((row * cols ) + j ))) (PreH21 : (((row * cols ) + j ) < (n * cols ))) (PreH22 : (INT_MIN <= (row * cols ))) (PreH23 : ((row * cols ) <= INT_MAX)) (PreH24 : (INT_MIN <= ((row * cols ) + j ))) (PreH25 : (((row * cols ) + j ) <= INT_MAX)) (PreH26 : (rep_matrix l n cols M )) (PreH27 : (mat_mod zp n cols M )) (PreH28 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) ((@replace_Znth Z) (((row * cols ) + j )) (out) (lcur)) )
  **  (store_Z v (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
|--
  (EX (lcur_2: (@list Z))  (tv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ (0 <= ((row * cols ) + (j + 1 ) )) ”
  &&  “ (((row * cols ) + (j + 1 ) ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + (j + 1 ) )) ”
  &&  “ (((row * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur_2 n cols M zp row zinv (j + 1 ) ) ”
  &&  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur_2 ))
  ||
  (EX (lcur_2: (@list Z))  (tv: Z) ,
  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cols) ”
  &&  “ ((j + 1 ) >= cols) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + (j + 1 ) )) ”
  &&  “ (((row * cols ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur_2 n cols M zp row zinv (j + 1 ) ) ”
  &&  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur_2 ))
.

Definition row_scale_mod_gmp_return_wit_1 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition row_scale_mod_gmp_return_wit_2 :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  EX (l2: (@list Z)) ,
  “ (rep_matrix l2 n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  “ (mat_mod zp n (n + 1 ) (matrix_row_scale_mod (zp) (M) (row) (zinv)) ) ”
  &&  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l2 )
).

Definition row_scale_mod_gmp_partial_solve_wit_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z)  (PreH1 : (aug <> 0)) (PreH2 : (p <> 0)) (PreH3 : (inv <> 0)) (PreH4 : (0 <= n)) (PreH5 : (n <= 256)) (PreH6 : (zp > 0)) (PreH7 : (0 <= (n * (n + 1 ) ))) (PreH8 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= zinv)) (PreH12 : (zinv < zp)) (PreH13 : (rep_matrix l n (n + 1 ) M )) (PreH14 : (mat_mod zp n (n + 1 ) M )),
  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (aug <> 0) ”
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
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition row_scale_mod_gmp_partial_solve_wit_2 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (zp > 0)) (PreH8 : (0 <= (n * (n + 1 ) ))) (PreH9 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH10 : (0 <= row)) (PreH11 : (row < n)) (PreH12 : (0 <= zinv)) (PreH13 : (zinv < zp)) (PreH14 : (rep_matrix l n (n + 1 ) M )) (PreH15 : (mat_mod zp n (n + 1 ) M )),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
|--
  “ (retval <> 0) ”
  &&  “ (aug <> 0) ”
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
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * (n + 1 ) ) l )
.

Definition row_scale_mod_gmp_partial_solve_wit_3 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j < cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  (store_Z v tv )
  **  (store_Z (aug + (((row * cols ) + j ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((row * cols ) + j )) (lcur) (0)) )
  **  (store_Z inv zinv )
  **  (mpz_missing_i aug ((row * cols ) + j ) 0 (n * cols ) lcur )
  **  (store_Z p zp )
.

Definition row_scale_mod_gmp_partial_solve_wit_4_pure :=
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z v (((@Znth Z) (((row * cols ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z p zp )
|--
  “ ((aug + (((row * (n + 1 ) ) + j ) * sizeof( "__mpz_struct" ))) <> 0) ”
) \/
(
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (row <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (cols >= INT_MIN)) (PreH7 : (row >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (((row * cols ) + j ) >= INT_MIN)) (PreH10 : (j < cols)) (PreH11 : (aug <> 0)) (PreH12 : (p <> 0)) (PreH13 : (inv <> 0)) (PreH14 : (v <> 0)) (PreH15 : (cols = (n + 1 ))) (PreH16 : (cols = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (zp > 0)) (PreH20 : (0 <= (n * cols ))) (PreH21 : ((n * cols ) <= INT_MAX)) (PreH22 : (0 <= row)) (PreH23 : (row < n)) (PreH24 : (0 <= zinv)) (PreH25 : (zinv < zp)) (PreH26 : (0 <= j)) (PreH27 : (j <= cols)) (PreH28 : (0 <= ((row * cols ) + j ))) (PreH29 : (((row * cols ) + j ) < (n * cols ))) (PreH30 : (INT_MIN <= (row * cols ))) (PreH31 : ((row * cols ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((row * cols ) + j ))) (PreH33 : (((row * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z v (((@Znth Z) (((row * cols ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z p zp )
|--
  “ ((aug + (((row * (n + 1 ) ) + j ) * sizeof( "__mpz_struct" ))) <> 0) ”
).

Definition row_scale_mod_gmp_partial_solve_wit_4_pure_split_goal_1 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (row <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (cols >= INT_MIN)) (PreH7 : (row >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (((row * cols ) + j ) >= INT_MIN)) (PreH10 : (j < cols)) (PreH11 : (aug <> 0)) (PreH12 : (p <> 0)) (PreH13 : (inv <> 0)) (PreH14 : (v <> 0)) (PreH15 : (cols = (n + 1 ))) (PreH16 : (cols = (n + 1 ))) (PreH17 : (0 <= n)) (PreH18 : (n <= 256)) (PreH19 : (zp > 0)) (PreH20 : (0 <= (n * cols ))) (PreH21 : ((n * cols ) <= INT_MAX)) (PreH22 : (0 <= row)) (PreH23 : (row < n)) (PreH24 : (0 <= zinv)) (PreH25 : (zinv < zp)) (PreH26 : (0 <= j)) (PreH27 : (j <= cols)) (PreH28 : (0 <= ((row * cols ) + j ))) (PreH29 : (((row * cols ) + j ) < (n * cols ))) (PreH30 : (INT_MIN <= (row * cols ))) (PreH31 : ((row * cols ) <= INT_MAX)) (PreH32 : (INT_MIN <= ((row * cols ) + j ))) (PreH33 : (((row * cols ) + j ) <= INT_MAX)) (PreH34 : (rep_matrix l n cols M )) (PreH35 : (mat_mod zp n cols M )) (PreH36 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z v (((@Znth Z) (((row * cols ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z inv zinv )
  **  ((( &( "cell" ) )) # Ptr  |-> (aug + (((row * cols ) + j ) * sizeof( "__mpz_struct" ))))
  **  ((( &( "idx" ) )) # Int  |-> ((row * cols ) + j ))
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "v" ) )) # Ptr  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (store_Z p zp )
|--
  “ ((aug + (((row * (n + 1 ) ) + j ) * sizeof( "__mpz_struct" ))) <> 0) ”
.

Definition row_scale_mod_gmp_partial_solve_wit_4_aux :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j < cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (mpz_array aug (n * cols ) lcur )
  **  (store_Z v (((@Znth Z) (((row * cols ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z inv zinv )
  **  (store_Z p zp )
|--
  “ ((aug + (((row * cols ) + j ) * sizeof( "__mpz_struct" ))) <> 0) ”
  &&  “ (zp > 0) ”
  &&  “ (j < cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  (store_Z (aug + (((row * cols ) + j ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((row * cols ) + j )) (lcur) (0)) )
  **  (store_Z v (((@Znth Z) (((row * (n + 1 ) ) + j )) (lcur) (0)) * zinv ) )
  **  (store_Z p zp )
  **  (mpz_missing_i aug ((row * cols ) + j ) 0 (n * cols ) lcur )
  **  (store_Z inv zinv )
.

Definition row_scale_mod_gmp_partial_solve_wit_4 := row_scale_mod_gmp_partial_solve_wit_4_pure -> row_scale_mod_gmp_partial_solve_wit_4_aux.

Definition row_scale_mod_gmp_partial_solve_wit_5 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_scale_mod_gmp_partial_solve_wit_6 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (tv: Z) (v: Z) (cols: Z) (j: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  (store_Z v tv )
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_scale_mod_gmp_partial_solve_wit_7 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (0 <= ((row * cols ) + j ))) (PreH20 : (((row * cols ) + j ) < (n * cols ))) (PreH21 : (INT_MIN <= (row * cols ))) (PreH22 : ((row * cols ) <= INT_MAX)) (PreH23 : (INT_MIN <= ((row * cols ) + j ))) (PreH24 : (((row * cols ) + j ) <= INT_MAX)) (PreH25 : (rep_matrix l n cols M )) (PreH26 : (mat_mod zp n cols M )) (PreH27 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (0 <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) < (n * cols )) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
.

Definition row_scale_mod_gmp_partial_solve_wit_8 :=
forall (M: matrix) (l: (@list Z)) (zp: Z) (zinv: Z) (n: Z) (p: Z) (aug: Z) (row: Z) (inv: Z) (lcur: (@list Z)) (v: Z) (cols: Z) (j: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (j >= cols)) (PreH2 : (aug <> 0)) (PreH3 : (p <> 0)) (PreH4 : (inv <> 0)) (PreH5 : (v <> 0)) (PreH6 : (cols = (n + 1 ))) (PreH7 : (cols = (n + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n <= 256)) (PreH10 : (zp > 0)) (PreH11 : (0 <= (n * cols ))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (0 <= row)) (PreH14 : (row < n)) (PreH15 : (0 <= zinv)) (PreH16 : (zinv < zp)) (PreH17 : (0 <= j)) (PreH18 : (j <= cols)) (PreH19 : (j >= cols)) (PreH20 : (INT_MIN <= (row * cols ))) (PreH21 : ((row * cols ) <= INT_MAX)) (PreH22 : (INT_MIN <= ((row * cols ) + j ))) (PreH23 : (((row * cols ) + j ) <= INT_MAX)) (PreH24 : (rep_matrix l n cols M )) (PreH25 : (mat_mod zp n cols M )) (PreH26 : (row_scale_prefix lcur n cols M zp row zinv j )),
  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
|--
  “ (j >= cols) ”
  &&  “ (aug <> 0) ”
  &&  “ (p <> 0) ”
  &&  “ (inv <> 0) ”
  &&  “ (v <> 0) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= (n * cols )) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= zinv) ”
  &&  “ (zinv < zp) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cols) ”
  &&  “ (j >= cols) ”
  &&  “ (INT_MIN <= (row * cols )) ”
  &&  “ ((row * cols ) <= INT_MAX) ”
  &&  “ (INT_MIN <= ((row * cols ) + j )) ”
  &&  “ (((row * cols ) + j ) <= INT_MAX) ”
  &&  “ (rep_matrix l n cols M ) ”
  &&  “ (mat_mod zp n cols M ) ”
  &&  “ (row_scale_prefix lcur n cols M zp row zinv j ) ”
  &&  ((&((v)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((v)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z p zp )
  **  (store_Z inv zinv )
  **  (mpz_array aug (n * cols ) lcur )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_row_scale_mod_gmp_safety_wit_1 : row_scale_mod_gmp_safety_wit_1.
Axiom proof_of_row_scale_mod_gmp_safety_wit_2 : row_scale_mod_gmp_safety_wit_2.
Axiom proof_of_row_scale_mod_gmp_safety_wit_3 : row_scale_mod_gmp_safety_wit_3.
Axiom proof_of_row_scale_mod_gmp_safety_wit_4 : row_scale_mod_gmp_safety_wit_4.
Axiom proof_of_row_scale_mod_gmp_safety_wit_5 : row_scale_mod_gmp_safety_wit_5.
Axiom proof_of_row_scale_mod_gmp_safety_wit_6 : row_scale_mod_gmp_safety_wit_6.
Axiom proof_of_row_scale_mod_gmp_safety_wit_7 : row_scale_mod_gmp_safety_wit_7.
Axiom proof_of_row_scale_mod_gmp_safety_wit_8 : row_scale_mod_gmp_safety_wit_8.
Axiom proof_of_row_scale_mod_gmp_entail_wit_1 : row_scale_mod_gmp_entail_wit_1.
Axiom proof_of_row_scale_mod_gmp_entail_wit_2 : row_scale_mod_gmp_entail_wit_2.
Axiom proof_of_row_scale_mod_gmp_return_wit_1 : row_scale_mod_gmp_return_wit_1.
Axiom proof_of_row_scale_mod_gmp_return_wit_2 : row_scale_mod_gmp_return_wit_2.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_1 : row_scale_mod_gmp_partial_solve_wit_1.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_2 : row_scale_mod_gmp_partial_solve_wit_2.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_3 : row_scale_mod_gmp_partial_solve_wit_3.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_4_pure : row_scale_mod_gmp_partial_solve_wit_4_pure.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_4 : row_scale_mod_gmp_partial_solve_wit_4.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_5 : row_scale_mod_gmp_partial_solve_wit_5.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_6 : row_scale_mod_gmp_partial_solve_wit_6.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_7 : row_scale_mod_gmp_partial_solve_wit_7.
Axiom proof_of_row_scale_mod_gmp_partial_solve_wit_8 : row_scale_mod_gmp_partial_solve_wit_8.

End VC_Correct.
