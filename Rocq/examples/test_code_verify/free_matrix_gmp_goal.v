From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.free_matrix_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.

Module Specs.
Module mpz_clear.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  ((store_Z x z )))
  (fun x (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End mpz_clear.
Module free.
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
End free.
Module free_matrix_gmp.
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
End free_matrix_gmp.
End Specs.

Module FnPtrSpec.
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module free.
Definition mpz_headers : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.mpz_headers.
End free.
Module free_matrix_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_matrix_gmp" ) ) Specs.free_matrix_gmp.default.
End free_matrix_gmp.
End FnPtrSpec.

(*----- Function free_matrix_gmp -----*)

Definition free_matrix_gmp_safety_wit_1 :=
forall (l: (@list Z)) (rows: Z) (cols: Z) (matrix: Z)  (PreH1 : (0 <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : (0 <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols ) <= INT_MAX)) (PreH6 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH7 : (((rows * cols ) > 0) -> (matrix <> 0))),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  (mpz_array matrix (rows * cols ) l )
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition free_matrix_gmp_safety_wit_2 :=
forall (l: (@list Z)) (rows: Z) (cols: Z) (matrix: Z)  (PreH1 : (0 <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : (0 <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols ) <= INT_MAX)) (PreH6 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH7 : (((rows * cols ) > 0) -> (matrix <> 0))),
  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  (mpz_array matrix (rows * cols ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition free_matrix_gmp_safety_wit_3 :=
forall (l: (@list Z)) (rows: Z) (cols: Z) (matrix: Z)  (PreH1 : ((rows * cols ) <> 0)) (PreH2 : (0 <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : (0 <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols ) <= INT_MAX)) (PreH7 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH8 : (((rows * cols ) > 0) -> (matrix <> 0))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  (mpz_array matrix (rows * cols ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition free_matrix_gmp_safety_wit_4 :=
forall (rows: Z) (cols: Z) (matrix: Z) (w: (@list Z)) (count: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i < count)) (PreH2 : (0 < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)),
  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_array_rec mpz_store matrix (i + 1 ) count ((@sublist Z) (1) ((count - i )) (w)) )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  (mpz_raw_range matrix 0 i )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition free_matrix_gmp_safety_wit_5 :=
forall (rows: Z) (cols: Z) (matrix: Z) (w: (@list Z)) (count: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i < count)) (PreH2 : (0 < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)),
  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_array_rec mpz_store matrix (i + 1 ) count ((@sublist Z) (1) ((count - i )) (w)) )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  (mpz_raw_range matrix 0 i )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition free_matrix_gmp_entail_wit_1 :=
(
forall (l: (@list Z)) (rows: Z) (cols: Z) (matrix: Z)  (PreH1 : ((rows * cols ) <> 0)) (PreH2 : (0 <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : (0 <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols ) <= INT_MAX)) (PreH7 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH8 : (((rows * cols ) > 0) -> (matrix <> 0))),
  (mpz_array matrix (rows * cols ) l )
|--
  EX (w: (@list Z)) ,
  “ (0 < (rows * cols )) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (rows * cols )) ”
  &&  (mpz_raw_range matrix 0 0 )
  **  (store_array_rec mpz_store matrix 0 (rows * cols ) w )
) \/
(
forall (l: (@list Z)) (rows: Z) (cols: Z) (matrix: Z)  (PreH1 : ((rows * cols ) <> 0)) (PreH2 : (0 <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : (0 <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols ) <= INT_MAX)) (PreH7 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH8 : (((rows * cols ) > 0) -> (matrix <> 0))),
  (mpz_array matrix (rows * cols ) l )
|--
  EX (w: (@list Z)) ,
  “ (0 < (rows * cols )) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (rows * cols )) ”
  &&  (mpz_raw_range matrix 0 0 )
  **  (store_array_rec mpz_store matrix 0 (rows * cols ) w )
).

Definition free_matrix_gmp_entail_wit_2 :=
(
forall (matrix: Z) (w: (@list Z)) (count: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (i < count)) (PreH2 : (0 < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)),
  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_array_rec mpz_store matrix (i + 1 ) count ((@sublist Z) (1) ((count - i )) (w)) )
  **  (mpz_raw_range matrix 0 i )
|--
  EX (w_2: (@list Z)) ,
  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  (mpz_raw_range matrix 0 (i + 1 ) )
  **  (store_array_rec mpz_store matrix (i + 1 ) count w_2 )
) \/
(
forall (matrix: Z) (w: (@list Z)) (count: Z) (i: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (i < count)) (PreH6 : (0 < count)) (PreH7 : (count <= INT_MAX)) (PreH8 : (matrix <> 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= count)),
  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_array_rec mpz_store matrix (i + 1 ) count ((@sublist Z) (1) ((count - i )) (w)) )
  **  (mpz_raw_range matrix 0 i )
|--
  EX (w_2: (@list Z)) ,
  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  (mpz_raw_range matrix 0 (i + 1 ) )
  **  (store_array_rec mpz_store matrix (i + 1 ) count w_2 )
).

Definition free_matrix_gmp_return_wit_1 :=
(
forall (l: (@list Z)) (rows: Z) (cols: Z) (matrix: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (0 <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : (0 <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols ) <= INT_MAX)) (PreH7 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH8 : (((rows * cols ) > 0) -> (matrix <> 0))),
  (mpz_array matrix (rows * cols ) l )
|--
  TT && emp 
) \/
(
forall (l: (@list Z)) (rows: Z) (cols: Z) (matrix: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (0 <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : (0 <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols ) <= INT_MAX)) (PreH7 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH8 : (((rows * cols ) > 0) -> (matrix <> 0))),
  (mpz_array matrix (rows * cols ) l )
|--
  TT && emp 
).

Definition free_matrix_gmp_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (rows: Z) (cols: Z) (matrix: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (0 <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : (0 <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols ) <= INT_MAX)) (PreH7 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH8 : (((rows * cols ) > 0) -> (matrix <> 0))),
  (mpz_array matrix (rows * cols ) l )
|--
  TT && emp 
.

Definition free_matrix_gmp_return_wit_2 :=
(
forall (matrix: Z) (w: (@list Z)) (count: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (0 < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)),
  (store_array_rec mpz_store matrix i count w )
|--
  TT && emp 
) \/
(
forall (matrix: Z) (w: (@list Z)) (count: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (0 < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)),
  (store_array_rec mpz_store matrix i count w )
|--
  TT && emp 
).

Definition free_matrix_gmp_return_wit_2_split_goal_spatial :=
forall (matrix: Z) (w: (@list Z)) (count: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (0 < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)),
  (store_array_rec mpz_store matrix i count w )
|--
  TT && emp 
.

Definition free_matrix_gmp_partial_solve_wit_1 :=
forall (matrix: Z) (w: (@list Z)) (count: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)),
  (mpz_raw_range matrix 0 i )
  **  (store_array_rec mpz_store matrix i count w )
|--
  “ (0 <= i) ”
  &&  “ (i < count) ”
  &&  “ (i < count) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  (store_array_rec mpz_store matrix i count w )
  **  (mpz_raw_range matrix 0 i )
.

Definition free_matrix_gmp_partial_solve_wit_2 :=
forall (matrix: Z) (w: (@list Z)) (count: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)),
  (store_Z (matrix + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (0) (w) (0)) )
  **  (store_array_rec mpz_store matrix (i + 1 ) count ((@sublist Z) (1) ((count - i )) (w)) )
  **  (mpz_raw_range matrix 0 i )
|--
  “ (i < count) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  (store_Z (matrix + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (0) (w) (0)) )
  **  (store_array_rec mpz_store matrix (i + 1 ) count ((@sublist Z) (1) ((count - i )) (w)) )
  **  (mpz_raw_range matrix 0 i )
.

Definition free_matrix_gmp_partial_solve_wit_3 :=
forall (matrix: Z) (w: (@list Z)) (count: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (0 < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)),
  (mpz_raw_range matrix 0 i )
  **  (store_array_rec mpz_store matrix i count w )
|--
  “ (matrix <> 0) ”
  &&  “ (0 < i) ”
  &&  “ (i >= count) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  (mpz_raw_range matrix 0 i )
  **  (store_array_rec mpz_store matrix i count w )
.

Definition free_matrix_gmp_which_implies_wit_1 :=
(
forall (w: (@list Z)) (i: Z) (count: Z) (matrix: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < count)),
  (store_array_rec mpz_store matrix i count w )
|--
  (store_Z (matrix + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (0) (w) (0)) )
  **  (store_array_rec mpz_store matrix (i + 1 ) count ((@sublist Z) (1) ((count - i )) (w)) )
) \/
(
forall (w: (@list Z)) (i: Z) (count: Z) (matrix: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < count)),
  (store_array_rec mpz_store matrix i count w )
|--
  (store_Z (matrix + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (0) (w) (0)) )
  **  (store_array_rec mpz_store matrix (i + 1 ) count ((@sublist Z) (1) ((count - i )) (w)) )
).

Definition free_matrix_gmp_which_implies_wit_1_split_goal_spatial :=
forall (w: (@list Z)) (i: Z) (count: Z) (matrix: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < count)),
  (store_array_rec mpz_store matrix i count w )
|--
  (store_Z (matrix + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (0) (w) (0)) )
  **  (store_array_rec mpz_store matrix (i + 1 ) count ((@sublist Z) (1) ((count - i )) (w)) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_free_matrix_gmp_safety_wit_1 : free_matrix_gmp_safety_wit_1.
Axiom proof_of_free_matrix_gmp_safety_wit_2 : free_matrix_gmp_safety_wit_2.
Axiom proof_of_free_matrix_gmp_safety_wit_3 : free_matrix_gmp_safety_wit_3.
Axiom proof_of_free_matrix_gmp_safety_wit_4 : free_matrix_gmp_safety_wit_4.
Axiom proof_of_free_matrix_gmp_safety_wit_5 : free_matrix_gmp_safety_wit_5.
Axiom proof_of_free_matrix_gmp_entail_wit_1 : free_matrix_gmp_entail_wit_1.
Axiom proof_of_free_matrix_gmp_entail_wit_2 : free_matrix_gmp_entail_wit_2.
Axiom proof_of_free_matrix_gmp_return_wit_1 : free_matrix_gmp_return_wit_1.
Axiom proof_of_free_matrix_gmp_return_wit_2 : free_matrix_gmp_return_wit_2.
Axiom proof_of_free_matrix_gmp_partial_solve_wit_1 : free_matrix_gmp_partial_solve_wit_1.
Axiom proof_of_free_matrix_gmp_partial_solve_wit_2 : free_matrix_gmp_partial_solve_wit_2.
Axiom proof_of_free_matrix_gmp_partial_solve_wit_3 : free_matrix_gmp_partial_solve_wit_3.
Axiom proof_of_free_matrix_gmp_which_implies_wit_1 : free_matrix_gmp_which_implies_wit_1.

End VC_Correct.
