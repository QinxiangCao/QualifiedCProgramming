From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.test_code_verify Require Import check_solution_mod_gmp_def.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.check_solution_mod_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.

Module Specs.
Module mod_norm_gmp.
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
End mod_norm_gmp.
Module mpz_cmp.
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
End mpz_cmp.
Module mpz_add.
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
End mpz_add.
Module mpz_mul.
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
End mpz_mul.
Module mpz_set_ui.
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
End mpz_set_ui.
Module mpz_clear.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (value: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  ((store_Z x value )))
  (fun x (_ : unit) =>
  (EX (size: Z)  (capacity: Z)  (limbs_ptr: Z) ,
  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)))
  F.
End mpz_clear.
Module mpz_init.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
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
Module check_solution_mod_gmp.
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
End check_solution_mod_gmp.
End Specs.

Module FnPtrSpec.
Module mod_norm_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_norm_gmp" ) ) Specs.mod_norm_gmp.low_level_spec.
End mod_norm_gmp.
Module mpz_cmp.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_cmp" ) ) Specs.mpz_cmp.neq.
End mpz_cmp.
Module mpz_add.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_add" ) ) Specs.mpz_add.r_eq_a.
End mpz_add.
Module mpz_mul.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_mul" ) ) Specs.mpz_mul.default.
End mpz_mul.
Module mpz_set_ui.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_set_ui" ) ) Specs.mpz_set_ui.default.
End mpz_set_ui.
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module mpz_init.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.default.
End mpz_init.
Module check_solution_mod_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "check_solution_mod_gmp" ) ) Specs.check_solution_mod_gmp.default.
End check_solution_mod_gmp.
End FnPtrSpec.

(*----- Function check_solution_mod_gmp -----*)

Definition check_solution_mod_gmp_safety_wit_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition check_solution_mod_gmp_safety_wit_2 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  ((( &( "cols" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_solution_mod_gmp_safety_wit_3 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  ((( &( "result" ) )) # Bool  |->_)
  **  (store_Z ( &( "residue" ) ) 0 )
  **  (store_Z ( &( "product" ) ) 0 )
  **  (store_Z ( &( "sum" ) ) 0 )
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_solution_mod_gmp_safety_wit_4 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "result" ) )) # Bool  |-> 1)
  **  (store_Z ( &( "residue" ) ) 0 )
  **  (store_Z ( &( "product" ) ) 0 )
  **  (store_Z ( &( "sum" ) ) 0 )
  **  ((( &( "cols" ) )) # Int  |-> (n + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_solution_mod_gmp_safety_wit_5 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 1)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ False ”
.

Definition check_solution_mod_gmp_safety_wit_6 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (result <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ False ”
.

Definition check_solution_mod_gmp_safety_wit_7 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (result <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 1)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_solution_mod_gmp_safety_wit_8 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (result <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 1)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((( &( "j" ) )) # Int  |->_)
  **  (store_Z ( &( "sum" ) ) 0 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_solution_mod_gmp_safety_wit_9 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (p <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= ((i * cols ) + j ))) (PreH17 : (((i * cols ) + j ) < (n * cols ))) (PreH18 : (0 <= ((i * cols ) + n ))) (PreH19 : (((i * cols ) + n ) < (n * cols ))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix )) (PreH22 : (mat_mod modulus n cols original_matrix )) (PreH23 : (rep_vector solution_entries n solution )) (PreH24 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ ((i * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * cols )) ”
.

Definition check_solution_mod_gmp_safety_wit_10 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (p <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= ((i * cols ) + j ))) (PreH17 : (((i * cols ) + j ) < (n * cols ))) (PreH18 : (0 <= ((i * cols ) + n ))) (PreH19 : (((i * cols ) + n ) < (n * cols ))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix )) (PreH22 : (mat_mod modulus n cols original_matrix )) (PreH23 : (rep_vector solution_entries n solution )) (PreH24 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) + (((@Znth Z) (((i * (n + 1 ) ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) ) )
  **  (store_Z ( &( "product" ) ) (((@Znth Z) (((i * (n + 1 ) ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition check_solution_mod_gmp_safety_wit_11 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (p <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= ((i * cols ) + j ))) (PreH17 : (((i * cols ) + j ) < (n * cols ))) (PreH18 : (0 <= ((i * cols ) + n ))) (PreH19 : (((i * cols ) + n ) < (n * cols ))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix )) (PreH22 : (mat_mod modulus n cols original_matrix )) (PreH23 : (rep_vector solution_entries n solution )) (PreH24 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) + (((@Znth Z) (((i * (n + 1 ) ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) ) )
  **  (store_Z ( &( "product" ) ) (((@Znth Z) (((i * (n + 1 ) ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_solution_mod_gmp_safety_wit_12 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z)  (PreH1 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (p <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH12 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j <= n)) (PreH17 : (0 <= ((i * cols ) + j ))) (PreH18 : (((i * cols ) + j ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + n ))) (PreH20 : (((i * cols ) + n ) < (n * cols ))) (PreH21 : (result = 1)) (PreH22 : (rep_matrix original_entries n cols original_matrix )) (PreH23 : (mat_mod modulus n cols original_matrix )) (PreH24 : (rep_vector solution_entries n solution )) (PreH25 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ ((i * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * cols )) ”
.

Definition check_solution_mod_gmp_safety_wit_13 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (normalized_value < ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH2 : (retval = (-1))) (PreH3 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH4 : (j >= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (p <> 0)) (PreH9 : (aug <> 0)) (PreH10 : (x <> 0)) (PreH11 : (0 < modulus)) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j <= n)) (PreH19 : (0 <= ((i * cols ) + j ))) (PreH20 : (((i * cols ) + j ) < (n * cols ))) (PreH21 : (0 <= ((i * cols ) + n ))) (PreH22 : (((i * cols ) + n ) < (n * cols ))) (PreH23 : (result = 1)) (PreH24 : (rep_matrix original_entries n cols original_matrix )) (PreH25 : (mat_mod modulus n cols original_matrix )) (PreH26 : (rep_vector solution_entries n solution )) (PreH27 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_solution_mod_gmp_safety_wit_14 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (normalized_value = ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH2 : (retval = 0)) (PreH3 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH4 : (j >= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (p <> 0)) (PreH9 : (aug <> 0)) (PreH10 : (x <> 0)) (PreH11 : (0 < modulus)) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j <= n)) (PreH19 : (0 <= ((i * cols ) + j ))) (PreH20 : (((i * cols ) + j ) < (n * cols ))) (PreH21 : (0 <= ((i * cols ) + n ))) (PreH22 : (((i * cols ) + n ) < (n * cols ))) (PreH23 : (result = 1)) (PreH24 : (rep_matrix original_entries n cols original_matrix )) (PreH25 : (mat_mod modulus n cols original_matrix )) (PreH26 : (rep_vector solution_entries n solution )) (PreH27 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_solution_mod_gmp_safety_wit_15 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (normalized_value > ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH2 : (retval = 1)) (PreH3 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH4 : (j >= n)) (PreH5 : (0 <= n)) (PreH6 : (n <= 256)) (PreH7 : (cols = (n + 1 ))) (PreH8 : (p <> 0)) (PreH9 : (aug <> 0)) (PreH10 : (x <> 0)) (PreH11 : (0 < modulus)) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j <= n)) (PreH19 : (0 <= ((i * cols ) + j ))) (PreH20 : (((i * cols ) + j ) < (n * cols ))) (PreH21 : (0 <= ((i * cols ) + n ))) (PreH22 : (((i * cols ) + n ) < (n * cols ))) (PreH23 : (result = 1)) (PreH24 : (rep_matrix original_entries n cols original_matrix )) (PreH25 : (mat_mod modulus n cols original_matrix )) (PreH26 : (rep_vector solution_entries n solution )) (PreH27 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_solution_mod_gmp_safety_wit_16 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (normalized_value < ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ False ”
.

Definition check_solution_mod_gmp_safety_wit_17 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value = ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ False ”
.

Definition check_solution_mod_gmp_safety_wit_18 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (normalized_value > ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ False ”
.

Definition check_solution_mod_gmp_safety_wit_19 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value < ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_solution_mod_gmp_safety_wit_20 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value > ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_solution_mod_gmp_safety_wit_21 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value < ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition check_solution_mod_gmp_safety_wit_22 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value < ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_solution_mod_gmp_safety_wit_23 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value > ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition check_solution_mod_gmp_safety_wit_24 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value > ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> 0)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_solution_mod_gmp_safety_wit_25 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (normalized_value = ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition check_solution_mod_gmp_safety_wit_26 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (normalized_value = ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition check_solution_mod_gmp_entail_wit_1 :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  (store_Z ( &( "residue" ) ) 0 )
  **  (store_Z ( &( "product" ) ) 0 )
  **  (store_Z ( &( "sum" ) ) 0 )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  EX (sum_value: Z)  (product_value: Z)  (residue_value: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * (n + 1 ) ) <= INT_MAX) ”
  &&  “ (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (1 = 1) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 0)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * (n + 1 ) ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  TT && emp 
|--
  “ forall (row : Z), (((0 <= row) /\ (row < 0)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * (n + 1 ) ) + n )) (original_entries) (0)) )) ”
  &&  emp
).

Definition check_solution_mod_gmp_entail_wit_1_split_goal_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  forall (row : Z), (((0 <= row) /\ (row < 0)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * (n + 1 ) ) + n )) (original_entries) (0)) ))
.

Definition check_solution_mod_gmp_entail_wit_2_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 0)) (PreH18 : (0 <= row)) (PreH19 : (row < i)) (PreH20 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
.

Definition check_solution_mod_gmp_entail_wit_2_2 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 1)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 1) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
.

Definition check_solution_mod_gmp_entail_wit_2_3 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 1)) (PreH19 : forall (row_2 : Z), (((0 <= row_2) /\ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Z) (((row_2 * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  (EX (sum_value_2: Z)  (product_value_2: Z)  (residue_value_2: Z)  (row: Z) ,
  “ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value_2 )
  **  (store_Z ( &( "product" ) ) product_value_2 )
  **  (store_Z ( &( "residue" ) ) residue_value_2 ))
  ||
  (“ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 1) ”
  &&  “ forall (row_2 : Z), (((0 <= row_2) /\ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Z) (((row_2 * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value ))
  ||
  (EX (sum_value_2: Z)  (product_value_2: Z)  (residue_value_2: Z)  (row: Z) ,
  “ (result = 0) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value_2 )
  **  (store_Z ( &( "product" ) ) product_value_2 )
  **  (store_Z ( &( "residue" ) ) residue_value_2 ))
.

Definition check_solution_mod_gmp_entail_wit_2_4 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (result = 0) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
.

Definition check_solution_mod_gmp_entail_wit_3_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (result <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 1)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (result <> 0) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 1) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
.

Definition check_solution_mod_gmp_entail_wit_3_2 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (result <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  EX (sum_value_2: Z)  (product_value_2: Z)  (residue_value_2: Z) ,
  “ (result <> 0) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 1) ”
  &&  “ forall (row_2 : Z), (((0 <= row_2) /\ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Z) (((row_2 * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value_2 )
  **  (store_Z ( &( "product" ) ) product_value_2 )
  **  (store_Z ( &( "residue" ) ) residue_value_2 )
.

Definition check_solution_mod_gmp_entail_wit_4 :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (result <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 1)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z ( &( "sum" ) ) 0 )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  EX (product_value_2: Z)  (residue_value_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= ((i * cols ) + 0 )) ”
  &&  “ (((i * cols ) + 0 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) < (n * cols )) ”
  &&  “ (result = 1) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (0)) )
  **  (store_Z ( &( "product" ) ) product_value_2 )
  **  (store_Z ( &( "residue" ) ) residue_value_2 )
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (result <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 1)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z ( &( "sum" ) ) 0 )
  **  (store_Z p modulus )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  EX (product_value_2: Z)  (residue_value_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= ((i * cols ) + 0 )) ”
  &&  “ (((i * cols ) + 0 ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) < (n * cols )) ”
  &&  “ (result = 1) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (0)) )
  **  (store_Z ( &( "product" ) ) product_value_2 )
  **  (store_Z ( &( "residue" ) ) residue_value_2 )
).

Definition check_solution_mod_gmp_entail_wit_5 :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (p <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= ((i * cols ) + j ))) (PreH17 : (((i * cols ) + j ) < (n * cols ))) (PreH18 : (0 <= ((i * cols ) + n ))) (PreH19 : (((i * cols ) + n ) < (n * cols ))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix )) (PreH22 : (mat_mod modulus n cols original_matrix )) (PreH23 : (rep_vector solution_entries n solution )) (PreH24 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) + (((@Znth Z) (((i * (n + 1 ) ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) ) )
  **  (store_Z ( &( "product" ) ) (((@Znth Z) (((i * (n + 1 ) ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z p modulus )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  EX (product_value: Z)  (residue_value_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= ((i * cols ) + (j + 1 ) )) ”
  &&  “ (((i * cols ) + (j + 1 ) ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) < (n * cols )) ”
  &&  “ (result = 1) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) ((j + 1 ))) )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value_2 )
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (p <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= ((i * cols ) + j ))) (PreH17 : (((i * cols ) + j ) < (n * cols ))) (PreH18 : (0 <= ((i * cols ) + n ))) (PreH19 : (((i * cols ) + n ) < (n * cols ))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix )) (PreH22 : (mat_mod modulus n cols original_matrix )) (PreH23 : (rep_vector solution_entries n solution )) (PreH24 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z ( &( "sum" ) ) ((dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) + (((@Znth Z) (((i * (n + 1 ) ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) ) )
  **  (store_Z ( &( "product" ) ) (((@Znth Z) (((i * (n + 1 ) ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) )
  **  (store_Z p modulus )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  EX (product_value: Z)  (residue_value_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= ((i * cols ) + (j + 1 ) )) ”
  &&  “ (((i * cols ) + (j + 1 ) ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) < (n * cols )) ”
  &&  “ (result = 1) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) ((j + 1 ))) )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value_2 )
).

Definition check_solution_mod_gmp_entail_wit_6_1 :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value < ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row_2 : Z), (((0 <= row_2) /\ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Z) (((row_2 * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  EX (sum_value: Z)  (product_value_2: Z)  (residue_value: Z)  (row: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < (i + 1 )) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value_2 )
  **  (store_Z ( &( "residue" ) ) residue_value )
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value < ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = (-1))) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row_2 : Z), (((0 <= row_2) /\ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Z) (((row_2 * cols ) + n )) (original_entries) (0)) ))),
  TT && emp 
|--
  EX (row: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ (0 <= row) ”
  &&  “ (row < (i + 1 )) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * (n + 1 ) ) + n )) (original_entries) (0)) )) ”
  &&  emp
).

Definition check_solution_mod_gmp_entail_wit_6_2 :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value > ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row_2 : Z), (((0 <= row_2) /\ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Z) (((row_2 * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  EX (sum_value: Z)  (product_value_2: Z)  (residue_value: Z)  (row: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < (i + 1 )) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value_2 )
  **  (store_Z ( &( "residue" ) ) residue_value )
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (normalized_value > ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 1)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row_2 : Z), (((0 <= row_2) /\ (row_2 < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row_2) (n)) ((@Znth Z) (((row_2 * cols ) + n )) (original_entries) (0)) ))),
  TT && emp 
|--
  EX (row: Z) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ (0 <= row) ”
  &&  “ (row < (i + 1 )) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * (n + 1 ) ) + n )) (original_entries) (0)) )) ”
  &&  emp
).

Definition check_solution_mod_gmp_entail_wit_6_3 :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (normalized_value = ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  EX (sum_value: Z)  (product_value_2: Z)  (residue_value: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 1) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < (i + 1 ))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value_2 )
  **  (store_Z ( &( "residue" ) ) residue_value )
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (normalized_value = ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  TT && emp 
|--
  “ forall (row : Z), (((0 <= row) /\ (row < (i + 1 ))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * (n + 1 ) ) + n )) (original_entries) (0)) )) ”
  &&  emp
).

Definition check_solution_mod_gmp_entail_wit_6_3_split_goal_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (normalized_value = ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)))) (PreH3 : (retval = 0)) (PreH4 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH5 : (j >= n)) (PreH6 : (0 <= n)) (PreH7 : (n <= 256)) (PreH8 : (cols = (n + 1 ))) (PreH9 : (p <> 0)) (PreH10 : (aug <> 0)) (PreH11 : (x <> 0)) (PreH12 : (0 < modulus)) (PreH13 : ((n * cols ) <= INT_MAX)) (PreH14 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH15 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (0 <= ((i * cols ) + j ))) (PreH21 : (((i * cols ) + j ) < (n * cols ))) (PreH22 : (0 <= ((i * cols ) + n ))) (PreH23 : (((i * cols ) + n ) < (n * cols ))) (PreH24 : (result = 1)) (PreH25 : (rep_matrix original_entries n cols original_matrix )) (PreH26 : (mat_mod modulus n cols original_matrix )) (PreH27 : (rep_vector solution_entries n solution )) (PreH28 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  forall (row : Z), (((0 <= row) /\ (row < (i + 1 ))) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * (n + 1 ) ) + n )) (original_entries) (0)) ))
.

Definition check_solution_mod_gmp_return_wit_1 :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 0)) (PreH18 : (0 <= row)) (PreH19 : (row < i)) (PreH20 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ (result = 0) ”
  &&  “ ~((aug_solution_mod modulus n original_matrix solution )) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 0)) (PreH18 : (0 <= row)) (PreH19 : (row < i)) (PreH20 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
|--
  “ ~((aug_solution_mod modulus n original_matrix solution )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
).

Definition check_solution_mod_gmp_return_wit_1_split_goal_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 0)) (PreH18 : (0 <= row)) (PreH19 : (row < i)) (PreH20 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
|--
  “ ~((aug_solution_mod modulus n original_matrix solution )) ”
.

Definition check_solution_mod_gmp_return_wit_1_split_goal_spatial :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 0)) (PreH18 : (0 <= row)) (PreH19 : (row < i)) (PreH20 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
|--
  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition check_solution_mod_gmp_return_wit_2 :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 1)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ (result = 1) ”
  &&  “ (aug_solution_mod modulus n original_matrix solution ) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 1)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
|--
  “ (aug_solution_mod modulus n original_matrix solution ) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
).

Definition check_solution_mod_gmp_return_wit_2_split_goal_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 1)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
|--
  “ (aug_solution_mod modulus n original_matrix solution ) ”
.

Definition check_solution_mod_gmp_return_wit_2_split_goal_spatial :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 1)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
|--
  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition check_solution_mod_gmp_return_wit_3 :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ (result = 0) ”
  &&  “ ~((aug_solution_mod modulus n original_matrix solution )) ”
  &&  “ (rep_matrix original_entries n (n + 1 ) original_matrix ) ”
  &&  “ (mat_mod modulus n (n + 1 ) original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
|--
  “ ~((aug_solution_mod modulus n original_matrix solution )) ”
  &&  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
).

Definition check_solution_mod_gmp_return_wit_3_split_goal_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
|--
  “ ~((aug_solution_mod modulus n original_matrix solution )) ”
.

Definition check_solution_mod_gmp_return_wit_3_split_goal_spatial :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
|--
  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
.

Definition check_solution_mod_gmp_partial_solve_wit_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  (UndefStructPred__mpz_struct ( &( "residue" ) ) )
  **  (UndefStructPred__mpz_struct ( &( "product" ) ) )
  **  (UndefStructPred__mpz_struct ( &( "sum" ) ) )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ (p <> 0) ”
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
  &&  ((&(( &( "sum" ) )->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(( &( "sum" ) )->ₛ "_mp_size")) # Int  |->_)
  **  ((&(( &( "sum" ) )->ₛ "_mp_d")) # Ptr  |->_)
  **  (UndefStructPred__mpz_struct ( &( "residue" ) ) )
  **  (UndefStructPred__mpz_struct ( &( "product" ) ) )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
.

Definition check_solution_mod_gmp_partial_solve_wit_2 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  (store_Z ( &( "sum" ) ) 0 )
  **  (UndefStructPred__mpz_struct ( &( "residue" ) ) )
  **  (UndefStructPred__mpz_struct ( &( "product" ) ) )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ (p <> 0) ”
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
  &&  ((&(( &( "product" ) )->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(( &( "product" ) )->ₛ "_mp_size")) # Int  |->_)
  **  ((&(( &( "product" ) )->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z ( &( "sum" ) ) 0 )
  **  (UndefStructPred__mpz_struct ( &( "residue" ) ) )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
.

Definition check_solution_mod_gmp_partial_solve_wit_3 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z)  (PreH1 : (p <> 0)) (PreH2 : (0 < modulus)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : ((n > 0) -> (aug <> 0))) (PreH6 : ((n > 0) -> (x <> 0))) (PreH7 : ((n * (n + 1 ) ) <= INT_MAX)) (PreH8 : (((n * (n + 1 ) ) * mpz_sizeof ) <= UINT_MAX)) (PreH9 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (rep_matrix original_entries n (n + 1 ) original_matrix )) (PreH11 : (mat_mod modulus n (n + 1 ) original_matrix )) (PreH12 : (rep_vector solution_entries n solution )),
  (store_Z ( &( "product" ) ) 0 )
  **  (store_Z ( &( "sum" ) ) 0 )
  **  (UndefStructPred__mpz_struct ( &( "residue" ) ) )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
|--
  “ (p <> 0) ”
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
  &&  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |->_)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z ( &( "product" ) ) 0 )
  **  (store_Z ( &( "sum" ) ) 0 )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * (n + 1 ) ) original_entries )
  **  (mpz_array x n solution_entries )
.

Definition check_solution_mod_gmp_partial_solve_wit_4 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (result <> 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 1)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (result <> 0) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 1) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_5 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (p <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= ((i * cols ) + j ))) (PreH17 : (((i * cols ) + j ) < (n * cols ))) (PreH18 : (0 <= ((i * cols ) + n ))) (PreH19 : (((i * cols ) + n ) < (n * cols ))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix )) (PreH22 : (mat_mod modulus n cols original_matrix )) (PreH23 : (rep_vector solution_entries n solution )) (PreH24 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * cols ) + j )) ”
  &&  “ (((i * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) < (n * cols )) ”
  &&  “ (result = 1) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z (aug + (((i * cols ) + j ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * cols ) + j )) (original_entries) (0)) )
  **  (store_Z (x + (j * sizeof( "__mpz_struct" ))) ((@Znth Z) (j) (solution_entries) (0)) )
  **  (mpz_missing_i x j 0 n solution_entries )
  **  (mpz_missing_i aug ((i * cols ) + j ) 0 (n * cols ) original_entries )
  **  (store_Z p modulus )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z ( &( "residue" ) ) residue_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_6 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (p <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= ((i * cols ) + j ))) (PreH17 : (((i * cols ) + j ) < (n * cols ))) (PreH18 : (0 <= ((i * cols ) + n ))) (PreH19 : (((i * cols ) + n ) < (n * cols ))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix )) (PreH22 : (mat_mod modulus n cols original_matrix )) (PreH23 : (rep_vector solution_entries n solution )) (PreH24 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) (((@Znth Z) (((i * cols ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) )
  **  (store_Z p modulus )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (( &( "sum" ) ) = ( &( "sum" ) )) ”
  &&  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * cols ) + j )) ”
  &&  “ (((i * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) < (n * cols )) ”
  &&  “ (result = 1) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z ( &( "product" ) ) (((@Znth Z) (((i * (n + 1 ) ) + j )) (original_entries) (0)) * ((@Znth Z) (j) (solution_entries) (0)) ) )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z p modulus )
  **  (store_Z ( &( "residue" ) ) residue_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_7_pure :=
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (p <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= ((i * cols ) + j ))) (PreH17 : (((i * cols ) + j ) < (n * cols ))) (PreH18 : (0 <= ((i * cols ) + n ))) (PreH19 : (((i * cols ) + n ) < (n * cols ))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix )) (PreH22 : (mat_mod modulus n cols original_matrix )) (PreH23 : (rep_vector solution_entries n solution )) (PreH24 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (( &( "residue" ) ) <> 0) ”
) \/
(
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (result <= 1)) (PreH2 : (result >= 0)) (PreH3 : (i <= INT_MAX)) (PreH4 : (cols <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j >= n)) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (cols = (n + 1 ))) (PreH13 : (p <> 0)) (PreH14 : (aug <> 0)) (PreH15 : (x <> 0)) (PreH16 : (0 < modulus)) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH19 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= j)) (PreH23 : (j <= n)) (PreH24 : (0 <= ((i * cols ) + j ))) (PreH25 : (((i * cols ) + j ) < (n * cols ))) (PreH26 : (0 <= ((i * cols ) + n ))) (PreH27 : (((i * cols ) + n ) < (n * cols ))) (PreH28 : (result = 1)) (PreH29 : (rep_matrix original_entries n cols original_matrix )) (PreH30 : (mat_mod modulus n cols original_matrix )) (PreH31 : (rep_vector solution_entries n solution )) (PreH32 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (( &( "residue" ) ) <> 0) ”
).

Definition check_solution_mod_gmp_partial_solve_wit_7_pure_split_goal_1 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (result <= 1)) (PreH2 : (result >= 0)) (PreH3 : (i <= INT_MAX)) (PreH4 : (cols <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j >= n)) (PreH10 : (0 <= n)) (PreH11 : (n <= 256)) (PreH12 : (cols = (n + 1 ))) (PreH13 : (p <> 0)) (PreH14 : (aug <> 0)) (PreH15 : (x <> 0)) (PreH16 : (0 < modulus)) (PreH17 : ((n * cols ) <= INT_MAX)) (PreH18 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH19 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= j)) (PreH23 : (j <= n)) (PreH24 : (0 <= ((i * cols ) + j ))) (PreH25 : (((i * cols ) + j ) < (n * cols ))) (PreH26 : (0 <= ((i * cols ) + n ))) (PreH27 : (((i * cols ) + n ) < (n * cols ))) (PreH28 : (result = 1)) (PreH29 : (rep_matrix original_entries n cols original_matrix )) (PreH30 : (mat_mod modulus n cols original_matrix )) (PreH31 : (rep_vector solution_entries n solution )) (PreH32 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "aug" ) )) # Ptr  |-> aug)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "result" ) )) # Bool  |-> result)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (( &( "residue" ) ) <> 0) ”
.

Definition check_solution_mod_gmp_partial_solve_wit_7_aux :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z)  (PreH1 : (j >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (p <> 0)) (PreH6 : (aug <> 0)) (PreH7 : (x <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n * cols ) <= INT_MAX)) (PreH10 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= ((i * cols ) + j ))) (PreH17 : (((i * cols ) + j ) < (n * cols ))) (PreH18 : (0 <= ((i * cols ) + n ))) (PreH19 : (((i * cols ) + n ) < (n * cols ))) (PreH20 : (result = 1)) (PreH21 : (rep_matrix original_entries n cols original_matrix )) (PreH22 : (mat_mod modulus n cols original_matrix )) (PreH23 : (rep_vector solution_entries n solution )) (PreH24 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (( &( "residue" ) ) <> 0) ”
  &&  “ (modulus > 0) ”
  &&  “ (j >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * cols ) + j )) ”
  &&  “ (((i * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) < (n * cols )) ”
  &&  “ (result = 1) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "residue" ) ) residue_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_7 := check_solution_mod_gmp_partial_solve_wit_7_pure -> check_solution_mod_gmp_partial_solve_wit_7_aux.

Definition check_solution_mod_gmp_partial_solve_wit_8 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (product_value: Z) (cols: Z) (i: Z) (j: Z) (result: Z) (normalized_value: Z)  (PreH1 : (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value )) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (p <> 0)) (PreH7 : (aug <> 0)) (PreH8 : (x <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n * cols ) <= INT_MAX)) (PreH11 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH12 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j <= n)) (PreH17 : (0 <= ((i * cols ) + j ))) (PreH18 : (((i * cols ) + j ) < (n * cols ))) (PreH19 : (0 <= ((i * cols ) + n ))) (PreH20 : (((i * cols ) + n ) < (n * cols ))) (PreH21 : (result = 1)) (PreH22 : (rep_matrix original_entries n cols original_matrix )) (PreH23 : (mat_mod modulus n cols original_matrix )) (PreH24 : (rep_vector solution_entries n solution )) (PreH25 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (mod_norm_spec modulus (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) normalized_value ) ”
  &&  “ (j >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (p <> 0) ”
  &&  “ (aug <> 0) ”
  &&  “ (x <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * cols ) + j )) ”
  &&  “ (((i * cols ) + j ) < (n * cols )) ”
  &&  “ (0 <= ((i * cols ) + n )) ”
  &&  “ (((i * cols ) + n ) < (n * cols )) ”
  &&  “ (result = 1) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "residue" ) ) normalized_value )
  **  (store_Z (aug + (((i * cols ) + n ) * sizeof( "__mpz_struct" ))) ((@Znth Z) (((i * cols ) + n )) (original_entries) (0)) )
  **  (mpz_missing_i aug ((i * cols ) + n ) 0 (n * cols ) original_entries )
  **  (store_Z ( &( "sum" ) ) (dot_prod (original_matrix) ((vector_as_col (solution))) (i) (0) (j)) )
  **  (store_Z p modulus )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "product" ) ) product_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_9 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 0)) (PreH18 : (0 <= row)) (PreH19 : (row < i)) (PreH20 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "residue" ) ) residue_value )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_10 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 1)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 1) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "residue" ) ) residue_value )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_11 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (residue_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
  **  (store_Z ( &( "residue" ) ) residue_value )
|--
  “ (result = 0) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "residue" ) ) residue_value )
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_12 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z) (size: Z) (capacity: Z) (limbs_ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 0)) (PreH18 : (0 <= row)) (PreH19 : (row < i)) (PreH20 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "product" ) ) product_value )
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_13 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (cols: Z) (i: Z) (result: Z) (size: Z) (capacity: Z) (limbs_ptr: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 1)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 1) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "product" ) ) product_value )
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_14 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (product_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z) (size: Z) (capacity: Z) (limbs_ptr: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
  **  (store_Z ( &( "product" ) ) product_value )
|--
  “ (result = 0) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "product" ) ) product_value )
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
.

Definition check_solution_mod_gmp_partial_solve_wit_15 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z) (size: Z) (capacity: Z) (limbs_ptr: Z) (size_2: Z) (capacity_2: Z) (limbs_ptr_2: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 0)) (PreH18 : (0 <= row)) (PreH19 : (row < i)) (PreH20 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((&(( &( "product" ) )->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_alloc")) # Int  |-> capacity_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr_2)
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
|--
  “ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "sum" ) ) sum_value )
  **  ((&(( &( "product" ) )->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_alloc")) # Int  |-> capacity_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr_2)
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
.

Definition check_solution_mod_gmp_partial_solve_wit_16 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (cols: Z) (i: Z) (result: Z) (size: Z) (capacity: Z) (limbs_ptr: Z) (size_2: Z) (capacity_2: Z) (limbs_ptr_2: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 256)) (PreH4 : (cols = (n + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (p <> 0)) (PreH8 : (0 < modulus)) (PreH9 : ((n > 0) -> (aug <> 0))) (PreH10 : ((n > 0) -> (x <> 0))) (PreH11 : ((n * cols ) <= INT_MAX)) (PreH12 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH13 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (rep_matrix original_entries n cols original_matrix )) (PreH15 : (mat_mod modulus n cols original_matrix )) (PreH16 : (rep_vector solution_entries n solution )) (PreH17 : (result = 1)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((&(( &( "product" ) )->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_alloc")) # Int  |-> capacity_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr_2)
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
|--
  “ (i >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 1) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < i)) -> (mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "sum" ) ) sum_value )
  **  ((&(( &( "product" ) )->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_alloc")) # Int  |-> capacity_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr_2)
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
.

Definition check_solution_mod_gmp_partial_solve_wit_17 :=
forall (original_matrix: matrix) (solution: vector) (original_entries: (@list Z)) (solution_entries: (@list Z)) (modulus: Z) (n: Z) (p: Z) (aug: Z) (x: Z) (sum_value: Z) (cols: Z) (i: Z) (result: Z) (row: Z) (size: Z) (capacity: Z) (limbs_ptr: Z) (size_2: Z) (capacity_2: Z) (limbs_ptr_2: Z)  (PreH1 : (result = 0)) (PreH2 : (i < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 256)) (PreH5 : (cols = (n + 1 ))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (p <> 0)) (PreH9 : (0 < modulus)) (PreH10 : ((n > 0) -> (aug <> 0))) (PreH11 : ((n > 0) -> (x <> 0))) (PreH12 : ((n * cols ) <= INT_MAX)) (PreH13 : (((n * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : ((n * mpz_sizeof ) <= UINT_MAX)) (PreH15 : (rep_matrix original_entries n cols original_matrix )) (PreH16 : (mat_mod modulus n cols original_matrix )) (PreH17 : (rep_vector solution_entries n solution )) (PreH18 : (result = 0)) (PreH19 : (0 <= row)) (PreH20 : (row < i)) (PreH21 : ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) ))),
  ((&(( &( "product" ) )->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_alloc")) # Int  |-> capacity_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr_2)
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
  **  (store_Z ( &( "sum" ) ) sum_value )
|--
  “ (result = 0) ”
  &&  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 256) ”
  &&  “ (cols = (n + 1 )) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p <> 0) ”
  &&  “ (0 < modulus) ”
  &&  “ ((n > 0) -> (aug <> 0)) ”
  &&  “ ((n > 0) -> (x <> 0)) ”
  &&  “ ((n * cols ) <= INT_MAX) ”
  &&  “ (((n * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ ((n * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (rep_matrix original_entries n cols original_matrix ) ”
  &&  “ (mat_mod modulus n cols original_matrix ) ”
  &&  “ (rep_vector solution_entries n solution ) ”
  &&  “ (result = 0) ”
  &&  “ (0 <= row) ”
  &&  “ (row < i) ”
  &&  “ ~((mod_norm_spec modulus (aug_linear_lhs (original_matrix) (solution) (row) (n)) ((@Znth Z) (((row * cols ) + n )) (original_entries) (0)) )) ”
  &&  (store_Z ( &( "sum" ) ) sum_value )
  **  ((&(( &( "product" ) )->ₛ "_mp_size")) # Int  |-> size_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_alloc")) # Int  |-> capacity_2)
  **  ((&(( &( "product" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr_2)
  **  ((&(( &( "residue" ) )->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(( &( "residue" ) )->ₛ "_mp_alloc")) # Int  |-> capacity)
  **  ((&(( &( "residue" ) )->ₛ "_mp_d")) # Ptr  |-> limbs_ptr)
  **  (store_Z p modulus )
  **  (mpz_array aug (n * cols ) original_entries )
  **  (mpz_array x n solution_entries )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_check_solution_mod_gmp_safety_wit_1 : check_solution_mod_gmp_safety_wit_1.
Axiom proof_of_check_solution_mod_gmp_safety_wit_2 : check_solution_mod_gmp_safety_wit_2.
Axiom proof_of_check_solution_mod_gmp_safety_wit_3 : check_solution_mod_gmp_safety_wit_3.
Axiom proof_of_check_solution_mod_gmp_safety_wit_4 : check_solution_mod_gmp_safety_wit_4.
Axiom proof_of_check_solution_mod_gmp_safety_wit_5 : check_solution_mod_gmp_safety_wit_5.
Axiom proof_of_check_solution_mod_gmp_safety_wit_6 : check_solution_mod_gmp_safety_wit_6.
Axiom proof_of_check_solution_mod_gmp_safety_wit_7 : check_solution_mod_gmp_safety_wit_7.
Axiom proof_of_check_solution_mod_gmp_safety_wit_8 : check_solution_mod_gmp_safety_wit_8.
Axiom proof_of_check_solution_mod_gmp_safety_wit_9 : check_solution_mod_gmp_safety_wit_9.
Axiom proof_of_check_solution_mod_gmp_safety_wit_10 : check_solution_mod_gmp_safety_wit_10.
Axiom proof_of_check_solution_mod_gmp_safety_wit_11 : check_solution_mod_gmp_safety_wit_11.
Axiom proof_of_check_solution_mod_gmp_safety_wit_12 : check_solution_mod_gmp_safety_wit_12.
Axiom proof_of_check_solution_mod_gmp_safety_wit_13 : check_solution_mod_gmp_safety_wit_13.
Axiom proof_of_check_solution_mod_gmp_safety_wit_14 : check_solution_mod_gmp_safety_wit_14.
Axiom proof_of_check_solution_mod_gmp_safety_wit_15 : check_solution_mod_gmp_safety_wit_15.
Axiom proof_of_check_solution_mod_gmp_safety_wit_16 : check_solution_mod_gmp_safety_wit_16.
Axiom proof_of_check_solution_mod_gmp_safety_wit_17 : check_solution_mod_gmp_safety_wit_17.
Axiom proof_of_check_solution_mod_gmp_safety_wit_18 : check_solution_mod_gmp_safety_wit_18.
Axiom proof_of_check_solution_mod_gmp_safety_wit_19 : check_solution_mod_gmp_safety_wit_19.
Axiom proof_of_check_solution_mod_gmp_safety_wit_20 : check_solution_mod_gmp_safety_wit_20.
Axiom proof_of_check_solution_mod_gmp_safety_wit_21 : check_solution_mod_gmp_safety_wit_21.
Axiom proof_of_check_solution_mod_gmp_safety_wit_22 : check_solution_mod_gmp_safety_wit_22.
Axiom proof_of_check_solution_mod_gmp_safety_wit_23 : check_solution_mod_gmp_safety_wit_23.
Axiom proof_of_check_solution_mod_gmp_safety_wit_24 : check_solution_mod_gmp_safety_wit_24.
Axiom proof_of_check_solution_mod_gmp_safety_wit_25 : check_solution_mod_gmp_safety_wit_25.
Axiom proof_of_check_solution_mod_gmp_safety_wit_26 : check_solution_mod_gmp_safety_wit_26.
Axiom proof_of_check_solution_mod_gmp_entail_wit_1 : check_solution_mod_gmp_entail_wit_1.
Axiom proof_of_check_solution_mod_gmp_entail_wit_2_1 : check_solution_mod_gmp_entail_wit_2_1.
Axiom proof_of_check_solution_mod_gmp_entail_wit_2_2 : check_solution_mod_gmp_entail_wit_2_2.
Axiom proof_of_check_solution_mod_gmp_entail_wit_2_3 : check_solution_mod_gmp_entail_wit_2_3.
Axiom proof_of_check_solution_mod_gmp_entail_wit_2_4 : check_solution_mod_gmp_entail_wit_2_4.
Axiom proof_of_check_solution_mod_gmp_entail_wit_3_1 : check_solution_mod_gmp_entail_wit_3_1.
Axiom proof_of_check_solution_mod_gmp_entail_wit_3_2 : check_solution_mod_gmp_entail_wit_3_2.
Axiom proof_of_check_solution_mod_gmp_entail_wit_4 : check_solution_mod_gmp_entail_wit_4.
Axiom proof_of_check_solution_mod_gmp_entail_wit_5 : check_solution_mod_gmp_entail_wit_5.
Axiom proof_of_check_solution_mod_gmp_entail_wit_6_1 : check_solution_mod_gmp_entail_wit_6_1.
Axiom proof_of_check_solution_mod_gmp_entail_wit_6_2 : check_solution_mod_gmp_entail_wit_6_2.
Axiom proof_of_check_solution_mod_gmp_entail_wit_6_3 : check_solution_mod_gmp_entail_wit_6_3.
Axiom proof_of_check_solution_mod_gmp_return_wit_1 : check_solution_mod_gmp_return_wit_1.
Axiom proof_of_check_solution_mod_gmp_return_wit_2 : check_solution_mod_gmp_return_wit_2.
Axiom proof_of_check_solution_mod_gmp_return_wit_3 : check_solution_mod_gmp_return_wit_3.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_1 : check_solution_mod_gmp_partial_solve_wit_1.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_2 : check_solution_mod_gmp_partial_solve_wit_2.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_3 : check_solution_mod_gmp_partial_solve_wit_3.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_4 : check_solution_mod_gmp_partial_solve_wit_4.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_5 : check_solution_mod_gmp_partial_solve_wit_5.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_6 : check_solution_mod_gmp_partial_solve_wit_6.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_7_pure : check_solution_mod_gmp_partial_solve_wit_7_pure.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_7 : check_solution_mod_gmp_partial_solve_wit_7.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_8 : check_solution_mod_gmp_partial_solve_wit_8.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_9 : check_solution_mod_gmp_partial_solve_wit_9.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_10 : check_solution_mod_gmp_partial_solve_wit_10.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_11 : check_solution_mod_gmp_partial_solve_wit_11.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_12 : check_solution_mod_gmp_partial_solve_wit_12.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_13 : check_solution_mod_gmp_partial_solve_wit_13.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_14 : check_solution_mod_gmp_partial_solve_wit_14.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_15 : check_solution_mod_gmp_partial_solve_wit_15.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_16 : check_solution_mod_gmp_partial_solve_wit_16.
Axiom proof_of_check_solution_mod_gmp_partial_solve_wit_17 : check_solution_mod_gmp_partial_solve_wit_17.

End VC_Correct.
