From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.copy_matrix_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.

Module Specs.
Module mpz_init_set.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), (_ as x)) =>
  (((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z x z )))
  (fun '((_ as r), (_ as x)) (_ : unit) =>
  ((store_Z r z )
  **  (store_Z x z )))
  F.
End mpz_init_set.
Module malloc.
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
End malloc.
Module copy_matrix_gmp.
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
End copy_matrix_gmp.
End Specs.

Module FnPtrSpec.
Module mpz_init_set.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init_set" ) ) Specs.mpz_init_set.default.
End mpz_init_set.
Module malloc.
Definition mpz_headers : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.mpz_headers.
End malloc.
Module copy_matrix_gmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_matrix_gmp" ) ) Specs.copy_matrix_gmp.default.
End copy_matrix_gmp.
End FnPtrSpec.

(*----- Function copy_matrix_gmp -----*)

Definition copy_matrix_gmp_safety_wit_1 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : (rows = r)) (PreH2 : (cols = c)) (PreH3 : (source = s)) (PreH4 : (0 <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : (0 <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols ) <= INT_MAX)) (PreH9 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((rows * cols ) = 0)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition copy_matrix_gmp_safety_wit_2 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : (rows = r)) (PreH2 : (cols = c)) (PreH3 : (source = s)) (PreH4 : (0 <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : (0 <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols ) <= INT_MAX)) (PreH9 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (source <> 0)),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition copy_matrix_gmp_safety_wit_3 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : (rows = r)) (PreH2 : (cols = c)) (PreH3 : (source = s)) (PreH4 : (0 <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : (0 <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols ) <= INT_MAX)) (PreH9 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH10 : ((rows * cols ) = 0)),
  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_matrix_gmp_safety_wit_4 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : (rows = r)) (PreH2 : (cols = c)) (PreH3 : (source = s)) (PreH4 : (0 <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : (0 <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols ) <= INT_MAX)) (PreH9 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH10 : (source <> 0)),
  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_matrix_gmp_safety_wit_5 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) <> 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((rows * cols ) = 0)),
  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ False ”
.

Definition copy_matrix_gmp_safety_wit_6 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((rows * cols ) = 0)),
  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_matrix_gmp_safety_wit_7 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : (source <> 0)),
  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_matrix_gmp_safety_wit_8 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((rows * cols ) <> 0)) (PreH3 : (rows = r)) (PreH4 : (cols = c)) (PreH5 : (source = s)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= INT_MAX)) (PreH8 : (0 <= cols)) (PreH9 : (cols <= INT_MAX)) (PreH10 : ((rows * cols ) <= INT_MAX)) (PreH11 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (source <> 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  (mpz_raw_range retval 0 ((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) ÷ mpz_sizeof ) )
  **  ((( &( "destination" ) )) # Ptr  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_matrix_gmp_safety_wit_9 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i < count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  (mpz_array s count l )
  **  (store_Z (destination + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (l) (0)) )
  **  ((( &( "destination" ) )) # Ptr  |-> destination)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (mpz_raw_range destination (i + 1 ) count )
  **  ((( &( "rows" ) )) # Int  |-> r)
  **  ((( &( "cols" ) )) # Int  |-> c)
  **  ((( &( "source" ) )) # Ptr  |-> s)
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition copy_matrix_gmp_safety_wit_10 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i < count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  (mpz_array s count l )
  **  (store_Z (destination + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (l) (0)) )
  **  ((( &( "destination" ) )) # Ptr  |-> destination)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (mpz_raw_range destination (i + 1 ) count )
  **  ((( &( "rows" ) )) # Int  |-> r)
  **  ((( &( "cols" ) )) # Int  |-> c)
  **  ((( &( "source" ) )) # Ptr  |-> s)
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition copy_matrix_gmp_entail_wit_1 :=
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((rows * cols ) <> 0)) (PreH3 : (rows = r)) (PreH4 : (cols = c)) (PreH5 : (source = s)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= INT_MAX)) (PreH8 : (0 <= cols)) (PreH9 : (cols <= INT_MAX)) (PreH10 : ((rows * cols ) <= INT_MAX)) (PreH11 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (source <> 0)),
  (mpz_raw_range retval 0 ((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) ÷ mpz_sizeof ) )
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ ((rows * cols ) = (r * c )) ”
  &&  “ (0 < (rows * cols )) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (rows * cols )) ”
  &&  “ (retval <> 0) ”
  &&  “ (s <> 0) ”
  &&  ((( &( "rows" ) )) # Int  |-> r)
  **  ((( &( "cols" ) )) # Int  |-> c)
  **  ((( &( "source" ) )) # Ptr  |-> s)
  **  (mpz_array s (rows * cols ) l )
  **  (store_array_rec mpz_store retval 0 0 ((@sublist Z) (0) (0) (l)) )
  **  (mpz_raw_range retval 0 (rows * cols ) )
) \/
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((rows * cols ) <> 0)) (PreH3 : (rows = r)) (PreH4 : (cols = c)) (PreH5 : (source = s)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= INT_MAX)) (PreH8 : (0 <= cols)) (PreH9 : (cols <= INT_MAX)) (PreH10 : ((rows * cols ) <= INT_MAX)) (PreH11 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (source <> 0)),
  (mpz_raw_range retval 0 ((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) ÷ mpz_sizeof ) )
  **  (mpz_array source (rows * cols ) l )
|--
  (mpz_array s (rows * cols ) l )
  **  (store_array_rec mpz_store retval 0 0 ((@sublist Z) (0) (0) (l)) )
  **  (mpz_raw_range retval 0 (rows * cols ) )
).

Definition copy_matrix_gmp_entail_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : ((rows * cols ) <> 0)) (PreH3 : (rows = r)) (PreH4 : (cols = c)) (PreH5 : (source = s)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= INT_MAX)) (PreH8 : (0 <= cols)) (PreH9 : (cols <= INT_MAX)) (PreH10 : ((rows * cols ) <= INT_MAX)) (PreH11 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH12 : (source <> 0)),
  (mpz_raw_range retval 0 ((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) ÷ mpz_sizeof ) )
  **  (mpz_array source (rows * cols ) l )
|--
  (mpz_array s (rows * cols ) l )
  **  (store_array_rec mpz_store retval 0 0 ((@sublist Z) (0) (0) (l)) )
  **  (mpz_raw_range retval 0 (rows * cols ) )
.

Definition copy_matrix_gmp_entail_wit_2 :=
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i < count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  (mpz_array s count l )
  **  (store_Z (destination + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (l) (0)) )
  **  (mpz_raw_range destination (i + 1 ) count )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
|--
  “ (count = (r * c )) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (destination <> 0) ”
  &&  “ (s <> 0) ”
  &&  (mpz_array s count l )
  **  (store_array_rec mpz_store destination 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l)) )
  **  (mpz_raw_range destination (i + 1 ) count )
) \/
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i < count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  (store_Z (destination + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (l) (0)) )
  **  (mpz_raw_range destination (i + 1 ) count )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
|--
  (store_array_rec mpz_store destination 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l)) )
  **  (mpz_raw_range destination (i + 1 ) count )
).

Definition copy_matrix_gmp_entail_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i < count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  (store_Z (destination + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (l) (0)) )
  **  (mpz_raw_range destination (i + 1 ) count )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
|--
  (store_array_rec mpz_store destination 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (l)) )
  **  (mpz_raw_range destination (i + 1 ) count )
.

Definition copy_matrix_gmp_return_wit_1 :=
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  (mpz_array s count l )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
  **  (mpz_raw_range destination i count )
|--
  “ ((r * c ) > 0) ”
  &&  “ (destination <> 0) ”
  &&  (mpz_array s (r * c ) l )
  **  (mpz_array destination (r * c ) l )
) \/
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  (mpz_array s count l )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
  **  (mpz_raw_range destination i count )
|--
  (mpz_array s (r * c ) l )
  **  (mpz_array destination (r * c ) l )
).

Definition copy_matrix_gmp_return_wit_1_split_goal_spatial :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i >= count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  (mpz_array s count l )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
  **  (mpz_raw_range destination i count )
|--
  (mpz_array s (r * c ) l )
  **  (mpz_array destination (r * c ) l )
.

Definition copy_matrix_gmp_return_wit_2 :=
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((rows * cols ) = 0)),
  (mpz_array source (rows * cols ) l )
|--
  “ ((r * c ) = 0) ”
  &&  “ (0 = 0) ”
  &&  (mpz_array s (r * c ) l )
  **  (mpz_array 0 (r * c ) l )
) \/
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((rows * cols ) = 0)),
  (mpz_array source (rows * cols ) l )
|--
  (mpz_array s (r * c ) l )
  **  (mpz_array 0 (r * c ) l )
).

Definition copy_matrix_gmp_return_wit_2_split_goal_spatial :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : ((rows * cols ) = 0)),
  (mpz_array source (rows * cols ) l )
|--
  (mpz_array s (r * c ) l )
  **  (mpz_array 0 (r * c ) l )
.

Definition copy_matrix_gmp_return_wit_3 :=
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : (source <> 0)),
  (mpz_array source (rows * cols ) l )
|--
  “ ((r * c ) = 0) ”
  &&  “ (0 = 0) ”
  &&  (mpz_array s (r * c ) l )
  **  (mpz_array 0 (r * c ) l )
) \/
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : (source <> 0)),
  (mpz_array source (rows * cols ) l )
|--
  (mpz_array s (r * c ) l )
  **  (mpz_array 0 (r * c ) l )
).

Definition copy_matrix_gmp_return_wit_3_split_goal_spatial :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) = 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : (source <> 0)),
  (mpz_array source (rows * cols ) l )
|--
  (mpz_array s (r * c ) l )
  **  (mpz_array 0 (r * c ) l )
.

Definition copy_matrix_gmp_partial_solve_wit_1_pure :=
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) <> 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : (source <> 0)),
  ((( &( "destination" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ (((unsigned_last_nbits (((r * c ) * sizeof( "__mpz_struct" ) )) (32)) % ( mpz_sizeof ) ) = 0) ”
  &&  “ ((unsigned_last_nbits (((r * c ) * sizeof( "__mpz_struct" ) )) (32)) <= UINT_MAX) ”
  &&  “ (0 < (unsigned_last_nbits (((r * c ) * sizeof( "__mpz_struct" ) )) (32))) ”
) \/
(
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols ) >= INT_MIN)) (PreH4 : ((rows * cols ) <> 0)) (PreH5 : (rows = r)) (PreH6 : (cols = c)) (PreH7 : (source = s)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= INT_MAX)) (PreH10 : (0 <= cols)) (PreH11 : (cols <= INT_MAX)) (PreH12 : ((rows * cols ) <= INT_MAX)) (PreH13 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (source <> 0)),
  ((( &( "destination" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ (0 < (unsigned_last_nbits (((r * c ) * sizeof( "__mpz_struct" ) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((r * c ) * sizeof( "__mpz_struct" ) )) (32)) <= UINT_MAX) ”
  &&  “ (((unsigned_last_nbits (((r * c ) * sizeof( "__mpz_struct" ) )) (32)) % ( mpz_sizeof ) ) = 0) ”
).

Definition copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_1 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols ) >= INT_MIN)) (PreH4 : ((rows * cols ) <> 0)) (PreH5 : (rows = r)) (PreH6 : (cols = c)) (PreH7 : (source = s)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= INT_MAX)) (PreH10 : (0 <= cols)) (PreH11 : (cols <= INT_MAX)) (PreH12 : ((rows * cols ) <= INT_MAX)) (PreH13 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (source <> 0)),
  ((( &( "destination" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ (0 < (unsigned_last_nbits (((r * c ) * sizeof( "__mpz_struct" ) )) (32))) ”
.

Definition copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_2 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols ) >= INT_MIN)) (PreH4 : ((rows * cols ) <> 0)) (PreH5 : (rows = r)) (PreH6 : (cols = c)) (PreH7 : (source = s)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= INT_MAX)) (PreH10 : (0 <= cols)) (PreH11 : (cols <= INT_MAX)) (PreH12 : ((rows * cols ) <= INT_MAX)) (PreH13 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (source <> 0)),
  ((( &( "destination" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ ((unsigned_last_nbits (((r * c ) * sizeof( "__mpz_struct" ) )) (32)) <= UINT_MAX) ”
.

Definition copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_3 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols ) >= INT_MIN)) (PreH4 : ((rows * cols ) <> 0)) (PreH5 : (rows = r)) (PreH6 : (cols = c)) (PreH7 : (source = s)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= INT_MAX)) (PreH10 : (0 <= cols)) (PreH11 : (cols <= INT_MAX)) (PreH12 : ((rows * cols ) <= INT_MAX)) (PreH13 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH14 : (source <> 0)),
  ((( &( "destination" ) )) # Ptr  |->_)
  **  ((( &( "count" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Ptr  |-> source)
  **  (mpz_array source (rows * cols ) l )
|--
  “ (((unsigned_last_nbits (((r * c ) * sizeof( "__mpz_struct" ) )) (32)) % ( mpz_sizeof ) ) = 0) ”
.

Definition copy_matrix_gmp_partial_solve_wit_1_aux :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (rows: Z) (cols: Z) (source: Z)  (PreH1 : ((rows * cols ) <> 0)) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : (0 <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (0 <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols ) <= INT_MAX)) (PreH10 : (((rows * cols ) * mpz_sizeof ) <= UINT_MAX)) (PreH11 : (source <> 0)),
  (mpz_array source (rows * cols ) l )
|--
  “ (0 < (unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) <= UINT_MAX) ”
  &&  “ (((unsigned_last_nbits (((rows * cols ) * sizeof( "__mpz_struct" ) )) (32)) % ( mpz_sizeof ) ) = 0) ”
  &&  “ ((rows * cols ) <> 0) ”
  &&  “ (rows = r) ”
  &&  “ (cols = c) ”
  &&  “ (source = s) ”
  &&  “ (0 <= rows) ”
  &&  “ (rows <= INT_MAX) ”
  &&  “ (0 <= cols) ”
  &&  “ (cols <= INT_MAX) ”
  &&  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ (((rows * cols ) * mpz_sizeof ) <= UINT_MAX) ”
  &&  “ (source <> 0) ”
  &&  (mpz_array source (rows * cols ) l )
.

Definition copy_matrix_gmp_partial_solve_wit_1 := copy_matrix_gmp_partial_solve_wit_1_pure -> copy_matrix_gmp_partial_solve_wit_1_aux.

Definition copy_matrix_gmp_partial_solve_wit_2 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i < count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  (mpz_array s count l )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
  **  (mpz_raw_range destination i count )
|--
  “ (0 <= i) ”
  &&  “ (i < count) ”
  &&  “ (i < count) ”
  &&  “ (count = (r * c )) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (destination <> 0) ”
  &&  “ (s <> 0) ”
  &&  (mpz_raw_range destination i count )
  **  (mpz_array s count l )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
.

Definition copy_matrix_gmp_partial_solve_wit_3 :=
forall (l: (@list Z)) (r: Z) (c: Z) (s: Z) (count: Z) (i: Z) (destination: Z)  (PreH1 : (i < count)) (PreH2 : (count = (r * c ))) (PreH3 : (0 < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= count)) (PreH7 : (destination <> 0)) (PreH8 : (s <> 0)),
  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_raw_range destination (i + 1 ) count )
  **  (mpz_array s count l )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
|--
  “ (i < count) ”
  &&  “ (count = (r * c )) ”
  &&  “ (0 < count) ”
  &&  “ (count <= INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (destination <> 0) ”
  &&  “ (s <> 0) ”
  &&  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z (s + (i * sizeof( "__mpz_struct" ))) ((@Znth Z) (i) (l) (0)) )
  **  (mpz_missing_i s i 0 count l )
  **  (mpz_raw_range destination (i + 1 ) count )
  **  (store_array_rec mpz_store destination 0 i ((@sublist Z) (0) (i) (l)) )
.

Definition copy_matrix_gmp_which_implies_wit_1 :=
(
forall (i: Z) (count: Z) (destination: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < count)),
  (mpz_raw_range destination i count )
|--
  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (mpz_raw_range destination (i + 1 ) count )
) \/
(
forall (i: Z) (count: Z) (destination: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < count)),
  (mpz_raw_range destination i count )
|--
  EX (x: Z)  (x_2: Z)  (x_3: Z) ,
  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> x_3)
  **  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> x_2)
  **  ((&(((destination + (i * sizeof( "__mpz_struct" ))))  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> x)
  **  (mpz_raw_range destination (i + 1 ) count )
).

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_copy_matrix_gmp_safety_wit_1 : copy_matrix_gmp_safety_wit_1.
Axiom proof_of_copy_matrix_gmp_safety_wit_2 : copy_matrix_gmp_safety_wit_2.
Axiom proof_of_copy_matrix_gmp_safety_wit_3 : copy_matrix_gmp_safety_wit_3.
Axiom proof_of_copy_matrix_gmp_safety_wit_4 : copy_matrix_gmp_safety_wit_4.
Axiom proof_of_copy_matrix_gmp_safety_wit_5 : copy_matrix_gmp_safety_wit_5.
Axiom proof_of_copy_matrix_gmp_safety_wit_6 : copy_matrix_gmp_safety_wit_6.
Axiom proof_of_copy_matrix_gmp_safety_wit_7 : copy_matrix_gmp_safety_wit_7.
Axiom proof_of_copy_matrix_gmp_safety_wit_8 : copy_matrix_gmp_safety_wit_8.
Axiom proof_of_copy_matrix_gmp_safety_wit_9 : copy_matrix_gmp_safety_wit_9.
Axiom proof_of_copy_matrix_gmp_safety_wit_10 : copy_matrix_gmp_safety_wit_10.
Axiom proof_of_copy_matrix_gmp_entail_wit_1 : copy_matrix_gmp_entail_wit_1.
Axiom proof_of_copy_matrix_gmp_entail_wit_2 : copy_matrix_gmp_entail_wit_2.
Axiom proof_of_copy_matrix_gmp_return_wit_1 : copy_matrix_gmp_return_wit_1.
Axiom proof_of_copy_matrix_gmp_return_wit_2 : copy_matrix_gmp_return_wit_2.
Axiom proof_of_copy_matrix_gmp_return_wit_3 : copy_matrix_gmp_return_wit_3.
Axiom proof_of_copy_matrix_gmp_partial_solve_wit_1_pure : copy_matrix_gmp_partial_solve_wit_1_pure.
Axiom proof_of_copy_matrix_gmp_partial_solve_wit_1 : copy_matrix_gmp_partial_solve_wit_1.
Axiom proof_of_copy_matrix_gmp_partial_solve_wit_2 : copy_matrix_gmp_partial_solve_wit_2.
Axiom proof_of_copy_matrix_gmp_partial_solve_wit_3 : copy_matrix_gmp_partial_solve_wit_3.
Axiom proof_of_copy_matrix_gmp_which_implies_wit_1 : copy_matrix_gmp_which_implies_wit_1.

End VC_Correct.
