From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.create_matrix_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.

Module Specs.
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
Module malloc.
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
End malloc.
Module create_matrix_gmp.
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
End create_matrix_gmp.
End Specs.

Module FnPtrSpec.
Module mpz_init.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.default.
End mpz_init.
Module malloc.
Definition mpz_headers : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.mpz_headers.
End malloc.
Module create_matrix_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "create_matrix_gmp" ) ) Specs.create_matrix_gmp.default.
End create_matrix_gmp.
End FnPtrSpec.

(*----- Function create_matrix_gmp -----*)

Definition create_matrix_gmp_safety_wit_1 :=
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : (rows = row_count)) (PreH2 : (cols = column_count)) (PreH3 : (0 <= rows)) (PreH4 : (rows <= INT_MAX)) (PreH5 : (0 <= cols)) (PreH6 : (cols <= INT_MAX)) (PreH7 : ((rows * cols ) <= INT_MAX)) (PreH8 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition create_matrix_gmp_safety_wit_2 :=
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : (rows = row_count)) (PreH2 : (cols = column_count)) (PreH3 : (0 <= rows)) (PreH4 : (rows <= INT_MAX)) (PreH5 : (0 <= cols)) (PreH6 : (cols <= INT_MAX)) (PreH7 : ((rows * cols ) <= INT_MAX)) (PreH8 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition create_matrix_gmp_safety_wit_3 :=
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : (0 <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : (0 <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols ) <= INT_MAX)) (PreH9 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition create_matrix_gmp_safety_wit_4 :=
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((rows * cols ) <> 0)) (PreH3 : (rows = row_count)) (PreH4 : (cols = column_count)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  (mpz_raw_range retval 0 ((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) ÷ mpz_sizeof ) )
  **  ((( &( "matrix" ) )) # Ptr  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition create_matrix_gmp_safety_wit_5 :=
forall (row_count: Z) (column_count: Z) (entries: (@list Z)) (count: Z) (matrix: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH6 : (matrix <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Z) (entries)) = i)) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0))),
  (store_Z (matrix + (i * sizeof( "__mpz_struct" ))) 0 )
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (mpz_raw_range matrix (i + 1 ) count )
  **  ((( &( "rows" ) )) # Int  |-> row_count)
  **  ((( &( "cols" ) )) # Int  |-> column_count)
  **  (mpz_array matrix i entries )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition create_matrix_gmp_safety_wit_6 :=
forall (row_count: Z) (column_count: Z) (entries: (@list Z)) (count: Z) (matrix: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH6 : (matrix <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Z) (entries)) = i)) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0))),
  (store_Z (matrix + (i * sizeof( "__mpz_struct" ))) 0 )
  **  ((( &( "matrix" ) )) # Ptr  |-> matrix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (mpz_raw_range matrix (i + 1 ) count )
  **  ((( &( "rows" ) )) # Int  |-> row_count)
  **  ((( &( "cols" ) )) # Int  |-> column_count)
  **  (mpz_array matrix i entries )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition create_matrix_gmp_entail_wit_1 :=
(
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((rows * cols ) <> 0)) (PreH3 : (rows = row_count)) (PreH4 : (cols = column_count)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  (mpz_raw_range retval 0 ((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) ÷ mpz_sizeof ) )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  EX (entries: (@list Z)) ,
  “ ((rows * cols ) = (row_count * column_count )) ”
  &&  “ (0 < (rows * cols )) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (retval <> 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (rows * cols )) ”
  &&  “ (((@Zlength Z) (entries)) = 0) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < 0)) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  ((( &( "rows" ) )) # Int  |-> row_count)
  **  ((( &( "cols" ) )) # Int  |-> column_count)
  **  (mpz_array retval 0 entries )
  **  (mpz_raw_range retval 0 (rows * cols ) )
) \/
(
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((rows * cols ) <> 0)) (PreH3 : (rows = row_count)) (PreH4 : (cols = column_count)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  (mpz_raw_range retval 0 ((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) ÷ mpz_sizeof ) )
|--
  EX (entries: (@list Z)) ,
  “ (cols = column_count) ”
  &&  “ (rows = row_count) ”
  &&  “ ((rows * cols ) = (row_count * column_count )) ”
  &&  “ (0 < (rows * cols )) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (retval <> 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (rows * cols )) ”
  &&  “ (((@Zlength Z) (entries)) = 0) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < 0)) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  (mpz_array retval 0 entries )
  **  (mpz_raw_range retval 0 (rows * cols ) )
).

Definition create_matrix_gmp_entail_wit_2 :=
(
forall (row_count: Z) (column_count: Z) (entries: (@list Z)) (count: Z) (matrix: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH6 : (matrix <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Z) (entries)) = i)) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0))),
  (store_Z (matrix + (i * sizeof( "__mpz_struct" ))) 0 )
  **  (mpz_raw_range matrix (i + 1 ) count )
  **  (mpz_array matrix i entries )
|--
  EX (entries_2: (@list Z)) ,
  “ (count = (row_count * column_count )) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ ((count * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (((@Zlength Z) (entries_2)) = (i + 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (i + 1 ))) -> (((@Znth Z) (index) (entries_2) (0)) = 0)) ”
  &&  (mpz_array matrix (i + 1 ) entries_2 )
  **  (mpz_raw_range matrix (i + 1 ) count )
) \/
(
forall (row_count: Z) (column_count: Z) (entries: (@list Z)) (count: Z) (matrix: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH6 : (matrix <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Z) (entries)) = i)) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0))),
  (store_Z (matrix + (i * sizeof( "__mpz_struct" ))) 0 )
  **  (mpz_raw_range matrix (i + 1 ) count )
  **  (mpz_array matrix i entries )
|--
  EX (entries_2: (@list Z)) ,
  “ (count = (row_count * column_count )) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ ((count * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (((@Zlength Z) (entries_2)) = (i + 1 )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (i + 1 ))) -> (((@Znth Z) (index) (entries_2) (0)) = 0)) ”
  &&  (mpz_array matrix (i + 1 ) entries_2 )
  **  (mpz_raw_range matrix (i + 1 ) count )
).

Definition create_matrix_gmp_return_wit_1 :=
(
forall (row_count: Z) (column_count: Z) (entries: (@list Z)) (count: Z) (matrix: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (row_count * column_count ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH6 : (matrix <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Z) (entries)) = i)) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0))),
  (mpz_array matrix i entries )
  **  (mpz_raw_range matrix i count )
|--
  EX (entries_2: (@list Z)) ,
  “ ((row_count * column_count ) > 0) ”
  &&  “ (matrix <> 0) ”
  &&  “ (((@Zlength Z) (entries_2)) = (row_count * column_count )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (row_count * column_count ))) -> (((@Znth Z) (index) (entries_2) (0)) = 0)) ”
  &&  (mpz_array matrix (row_count * column_count ) entries_2 )
) \/
(
forall (row_count: Z) (column_count: Z) (entries: (@list Z)) (count: Z) (matrix: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (row_count * column_count ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH6 : (matrix <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Z) (entries)) = i)) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0))),
  (mpz_array matrix i entries )
  **  (mpz_raw_range matrix i count )
|--
  EX (entries_2: (@list Z)) ,
  “ ((row_count * column_count ) > 0) ”
  &&  “ (matrix <> 0) ”
  &&  “ (((@Zlength Z) (entries_2)) = (row_count * column_count )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (row_count * column_count ))) -> (((@Znth Z) (index) (entries_2) (0)) = 0)) ”
  &&  (mpz_array matrix (row_count * column_count ) entries_2 )
).

Definition create_matrix_gmp_return_wit_2 :=
(
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : (0 <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : (0 <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols ) <= INT_MAX)) (PreH9 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  TT && emp 
|--
  EX (entries: (@list Z)) ,
  “ ((row_count * column_count ) = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (((@Zlength Z) (entries)) = (row_count * column_count )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (row_count * column_count ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  (mpz_array 0 (row_count * column_count ) entries )
) \/
(
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : (0 <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : (0 <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols ) <= INT_MAX)) (PreH9 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  TT && emp 
|--
  EX (entries: (@list Z)) ,
  “ ((row_count * column_count ) = 0) ”
  &&  “ (((@Zlength Z) (entries)) = (row_count * column_count )) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < (row_count * column_count ))) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  (mpz_array 0 (row_count * column_count ) entries )
).

Definition create_matrix_gmp_partial_solve_wit_1_pure :=
(
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : ((rows * cols ) <> 0)) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : (0 <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : (0 <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols ) <= INT_MAX)) (PreH9 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "matrix" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (((unsigned_last_nbits (((row_count * column_count ) * sizeof( "__mpz_struct" ) )) (32)) % ( mpz_sizeof ) ) = 0) ”
  &&  “ ((unsigned_last_nbits (((row_count * column_count ) * sizeof( "__mpz_struct" ) )) (32)) <= UINT_MAX) ”
  &&  “ (0 < (unsigned_last_nbits (((row_count * column_count ) * sizeof( "__mpz_struct" ) )) (32))) ”
  &&  “ (0 < mpz_sizeof) ”
) \/
(
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols ) >= INT_MIN)) (PreH4 : ((rows * cols ) <> 0)) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : (0 <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols ) <= INT_MAX)) (PreH12 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "matrix" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (0 < mpz_sizeof) ”
  &&  “ (0 < (unsigned_last_nbits (((row_count * column_count ) * sizeof( "__mpz_struct" ) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((row_count * column_count ) * sizeof( "__mpz_struct" ) )) (32)) <= UINT_MAX) ”
  &&  “ (((unsigned_last_nbits (((row_count * column_count ) * sizeof( "__mpz_struct" ) )) (32)) % ( mpz_sizeof ) ) = 0) ”
).

Definition create_matrix_gmp_partial_solve_wit_1_pure_split_goal_1 :=
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols ) >= INT_MIN)) (PreH4 : ((rows * cols ) <> 0)) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : (0 <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols ) <= INT_MAX)) (PreH12 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "matrix" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (0 < mpz_sizeof) ”
.

Definition create_matrix_gmp_partial_solve_wit_1_pure_split_goal_2 :=
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols ) >= INT_MIN)) (PreH4 : ((rows * cols ) <> 0)) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : (0 <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols ) <= INT_MAX)) (PreH12 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "matrix" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (0 < (unsigned_last_nbits (((row_count * column_count ) * sizeof( "__mpz_struct" ) )) (32))) ”
.

Definition create_matrix_gmp_partial_solve_wit_1_pure_split_goal_3 :=
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols ) >= INT_MIN)) (PreH4 : ((rows * cols ) <> 0)) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : (0 <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols ) <= INT_MAX)) (PreH12 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "matrix" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((unsigned_last_nbits (((row_count * column_count ) * sizeof( "__mpz_struct" ) )) (32)) <= UINT_MAX) ”
.

Definition create_matrix_gmp_partial_solve_wit_1_pure_split_goal_4 :=
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols ) >= INT_MIN)) (PreH4 : ((rows * cols ) <> 0)) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : (0 <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols ) <= INT_MAX)) (PreH12 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  ((( &( "matrix" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (((unsigned_last_nbits (((row_count * column_count ) * sizeof( "__mpz_struct" ) )) (32)) % ( mpz_sizeof ) ) = 0) ”
.

Definition create_matrix_gmp_partial_solve_wit_1_aux :=
forall (row_count: Z) (column_count: Z) (rows: Z) (cols: Z)  (PreH1 : ((rows * cols ) <> 0)) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : (0 <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : (0 <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols ) <= INT_MAX)) (PreH9 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)),
  TT && emp 
|--
  “ (0 < mpz_sizeof) ”
  &&  “ (0 < (unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) <= UINT_MAX) ”
  &&  “ (((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) % ( mpz_sizeof ) ) = 0) ”
  &&  “ ((rows * cols ) <> 0) ”
  &&  “ (rows = row_count) ”
  &&  “ (cols = column_count) ”
  &&  “ (0 <= rows) ”
  &&  “ (rows <= INT_MAX) ”
  &&  “ (0 <= cols) ”
  &&  “ (cols <= INT_MAX) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  emp
.

Definition create_matrix_gmp_partial_solve_wit_1 := create_matrix_gmp_partial_solve_wit_1_pure -> create_matrix_gmp_partial_solve_wit_1_aux.

Definition create_matrix_gmp_partial_solve_wit_2 :=
forall (row_count: Z) (column_count: Z) (entries: (@list Z)) (count: Z) (matrix: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH6 : (matrix <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Z) (entries)) = i)) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0))),
  (mpz_array matrix i entries )
  **  (mpz_raw_range matrix i count )
|--
  “ (0 <= i) ”
  &&  “ (i < count) ”
  &&  “ (i < count) ”
  &&  “ (count = (row_count * column_count )) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ ((count * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (((@Zlength Z) (entries)) = i) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  (mpz_raw_range matrix i count )
  **  (mpz_array matrix i entries )
.

Definition create_matrix_gmp_partial_solve_wit_3 :=
forall (row_count: Z) (column_count: Z) (entries: (@list Z)) (count: Z) (matrix: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof ) <= UINT_MAX)) (PreH6 : (matrix <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Z) (entries)) = i)) (PreH10 : forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0))),
  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_raw_range matrix (i + 1 ) count )
  **  (mpz_array matrix i entries )
|--
  “ (i < count) ”
  &&  “ (count = (row_count * column_count )) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ ((count * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (matrix <> 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (((@Zlength Z) (entries)) = i) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < i)) -> (((@Znth Z) (index) (entries) (0)) = 0)) ”
  &&  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_raw_range matrix (i + 1 ) count )
  **  (mpz_array matrix i entries )
.

Definition create_matrix_gmp_which_implies_wit_1 :=
(
forall (i: Z) (count: Z) (matrix: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < count)),
  (mpz_raw_range matrix i count )
|--
  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_raw_range matrix (i + 1 ) count )
) \/
(
forall (i: Z) (count: Z) (matrix: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < count)),
  (mpz_raw_range matrix i count )
|--
  EX (x: Z)  (x_2: Z)  (x_3: Z) ,
  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> x_3)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> x_2)
  **  ((&(((matrix + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> x)
  **  (mpz_raw_range matrix (i + 1 ) count )
).

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_create_matrix_gmp_safety_wit_1 : create_matrix_gmp_safety_wit_1.
Axiom proof_of_create_matrix_gmp_safety_wit_2 : create_matrix_gmp_safety_wit_2.
Axiom proof_of_create_matrix_gmp_safety_wit_3 : create_matrix_gmp_safety_wit_3.
Axiom proof_of_create_matrix_gmp_safety_wit_4 : create_matrix_gmp_safety_wit_4.
Axiom proof_of_create_matrix_gmp_safety_wit_5 : create_matrix_gmp_safety_wit_5.
Axiom proof_of_create_matrix_gmp_safety_wit_6 : create_matrix_gmp_safety_wit_6.
Axiom proof_of_create_matrix_gmp_entail_wit_1 : create_matrix_gmp_entail_wit_1.
Axiom proof_of_create_matrix_gmp_entail_wit_2 : create_matrix_gmp_entail_wit_2.
Axiom proof_of_create_matrix_gmp_return_wit_1 : create_matrix_gmp_return_wit_1.
Axiom proof_of_create_matrix_gmp_return_wit_2 : create_matrix_gmp_return_wit_2.
Axiom proof_of_create_matrix_gmp_partial_solve_wit_1_pure : create_matrix_gmp_partial_solve_wit_1_pure.
Axiom proof_of_create_matrix_gmp_partial_solve_wit_1 : create_matrix_gmp_partial_solve_wit_1.
Axiom proof_of_create_matrix_gmp_partial_solve_wit_2 : create_matrix_gmp_partial_solve_wit_2.
Axiom proof_of_create_matrix_gmp_partial_solve_wit_3 : create_matrix_gmp_partial_solve_wit_3.
Axiom proof_of_create_matrix_gmp_which_implies_wit_1 : create_matrix_gmp_which_implies_wit_1.

End VC_Correct.
