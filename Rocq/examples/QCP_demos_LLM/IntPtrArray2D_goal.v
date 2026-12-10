From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.
From SimpleC.Verification Require Import int_ptr_array2_strategy_goal.
From SimpleC.Verification Require Import int_ptr_array2_strategy_proof.

Module Specs.
Module max_fill.
Definition default : naive_C_Rules.Spec ([ *  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([ *  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as grid), ((_ as grid_rows), ((_ as grid_cols), (_ as capacity)))) =>
  (“ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < grid_rows)) -> (((@Zlength Z) ((Znth i rows inhabitant))) = grid_cols)) ”
  &&  “ forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < grid_rows)) /\ (0 <= j)) /\ (j < grid_cols)) -> ((0 <= (Znth j (Znth i rows inhabitant) 0)) /\ ((Znth j (Znth i rows inhabitant) 0) <= 1))) ”
  &&  (IntPtrArray2.full grid grid_rows rows )))
  (fun '((_ as grid), ((_ as grid_rows), ((_ as grid_cols), (_ as capacity)))) retval =>
  ((IntPtrArray2.full grid grid_rows rows )))
  F.
End max_fill.
End Specs.

Module FnPtrSpec.
Module max_fill.
Definition default : Assertion :=
  func_ptr_spec ( &( "max_fill" ) ) Specs.max_fill.default.
End max_fill.
End FnPtrSpec.

(*----- Function max_fill -----*)

Definition max_fill_safety_wit_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : (0 <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < grid_rows)) -> (((@Zlength Z) ((Znth i rows inhabitant))) = grid_cols))) (PreH9 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < grid_rows)) /\ (0 <= j)) /\ (j < grid_cols)) -> ((0 <= (Znth j (Znth i rows inhabitant) 0)) /\ ((Znth j (Znth i rows inhabitant) 0) <= 1)))),
  ((( &( "out" ) )) # Int  |->_)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_safety_wit_2 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : (0 <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < grid_rows)) -> (((@Zlength Z) ((Znth i rows inhabitant))) = grid_cols))) (PreH9 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < grid_rows)) /\ (0 <= j)) /\ (j < grid_cols)) -> ((0 <= (Znth j (Znth i rows inhabitant) 0)) /\ ((Znth j (Znth i rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_safety_wit_3 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_safety_wit_4 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < grid_rows)) (PreH3 : (0 <= grid_rows)) (PreH4 : (grid_rows <= 100)) (PreH5 : (0 <= grid_cols)) (PreH6 : (grid_cols <= 100)) (PreH7 : (1 <= capacity)) (PreH8 : (capacity <= 10)) (PreH9 : (0 <= i)) (PreH10 : (i < grid_rows)) (PreH11 : (0 <= sum)) (PreH12 : (sum <= grid_cols)) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))) (PreH15 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH18 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))) (PreH21 : (sum = 0)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_safety_wit_5 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ))
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition max_fill_safety_wit_6 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ))
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_safety_wit_7 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) )) ”
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) )) ”
).

Definition max_fill_safety_wit_7_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ) <= INT_MAX) ”
.

Definition max_fill_safety_wit_7_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) )) ”
.

Definition max_fill_safety_wit_8 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : (0 <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (0 <= i)) (PreH8 : (i < grid_rows)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= grid_cols)) (PreH11 : (0 <= out)) (PreH12 : (out <= (i * grid_cols ))) (PreH13 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH14 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_safety_wit_9 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) )) ”
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) )) ”
).

Definition max_fill_safety_wit_9_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= INT_MAX) ”
.

Definition max_fill_safety_wit_9_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((INT_MIN) <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) )) ”
.

Definition max_fill_safety_wit_10 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((((sum - 1 ) ÷ capacity ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((sum - 1 ) ÷ capacity ) + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((((sum - 1 ) ÷ capacity ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((sum - 1 ) ÷ capacity ) + 1 )) ”
).

Definition max_fill_safety_wit_10_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((((sum - 1 ) ÷ capacity ) + 1 ) <= INT_MAX) ”
.

Definition max_fill_safety_wit_10_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((INT_MIN) <= (((sum - 1 ) ÷ capacity ) + 1 )) ”
.

Definition max_fill_safety_wit_11 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (((sum - 1 ) <> (INT_MIN)) \/ (capacity <> (-1))) ”
  &&  “ (capacity <> 0) ”
.

Definition max_fill_safety_wit_12 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((sum - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum - 1 )) ”
.

Definition max_fill_safety_wit_13 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_safety_wit_14 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_safety_wit_15 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + (((sum - 1 ) ÷ capacity ) + 1 ) ))
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition max_fill_safety_wit_16 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + (((sum - 1 ) ÷ capacity ) + 1 ) ))
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_safety_wit_17 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition max_fill_safety_wit_18 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_entail_wit_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : (0 <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < grid_rows)) -> (((@Zlength Z) ((Znth i rows inhabitant))) = grid_cols))) (PreH9 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < grid_rows)) /\ (0 <= j)) /\ (j < grid_cols)) -> ((0 <= (Znth j (Znth i rows inhabitant) 0)) /\ ((Znth j (Znth i rows inhabitant) 0) <= 1)))),
  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * grid_cols )) ”
  &&  (IntPtrArray2.full grid grid_rows rows )
.

Definition max_fill_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  (IntPtrArray2.full grid grid_rows rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  “ (0 = 0) ”
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth i rows inhabitant))) (Znth i rows inhabitant) )
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
|--
  “ (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols) ”
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
).

Definition max_fill_entail_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth i rows inhabitant))) (Znth i rows inhabitant) )
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
|--
  “ (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols) ”
.

Definition max_fill_entail_wit_2_split_goal_spatial :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) ((Znth i rows inhabitant))) (Znth i rows inhabitant) )
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
|--
  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
.

Definition max_fill_entail_wit_3 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= i)) (PreH2 : (i < grid_rows)) (PreH3 : (0 <= grid_rows)) (PreH4 : (grid_rows <= 100)) (PreH5 : (0 <= grid_cols)) (PreH6 : (grid_cols <= 100)) (PreH7 : (1 <= capacity)) (PreH8 : (capacity <= 10)) (PreH9 : (0 <= i)) (PreH10 : (i < grid_rows)) (PreH11 : (0 <= sum)) (PreH12 : (sum <= grid_cols)) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))) (PreH15 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH16 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH18 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))) (PreH21 : (sum = 0)),
  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
|--
  EX (row_ptr_2: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= grid_cols) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= 0) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
.

Definition max_fill_entail_wit_4 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (row_ptr_2: Z) ,
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= grid_cols) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) )) ”
  &&  “ ((sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ) <= grid_cols) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) )) ”
  &&  “ ((sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ) <= (j + 1 )) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  TT && emp 
|--
  “ ((sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ) <= (j + 1 )) ”
  &&  “ (0 <= (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) )) ”
  &&  “ ((sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ) <= grid_cols) ”
  &&  “ (0 <= (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) )) ”
  &&  emp
).

Definition max_fill_entail_wit_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  ((sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ) <= (j + 1 ))
.

Definition max_fill_entail_wit_4_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (0 <= (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ))
.

Definition max_fill_entail_wit_4_split_goal_3 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  ((sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ) <= grid_cols)
.

Definition max_fill_entail_wit_4_split_goal_4 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (0 <= (sum + (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0) ))
.

Definition max_fill_entail_wit_5 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
|--
  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= grid_cols) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  (IntPtrArray2.full grid grid_rows rows )
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
|--
  (IntPtrArray2.full grid grid_rows rows )
).

Definition max_fill_entail_wit_5_split_goal_spatial :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
|--
  (IntPtrArray2.full grid grid_rows rows )
.

Definition max_fill_entail_wit_6_1 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= grid_rows) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  “ (0 <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) )) ”
  &&  “ ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= ((i + 1 ) * grid_cols )) ”
  &&  (IntPtrArray2.full grid grid_rows rows )
) \/
(
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  TT && emp 
|--
  “ ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= ((i + 1 ) * grid_cols )) ”
  &&  “ (0 <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) )) ”
  &&  emp
).

Definition max_fill_entail_wit_6_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= ((i + 1 ) * grid_cols ))
.

Definition max_fill_entail_wit_6_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  (0 <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) ))
.

Definition max_fill_entail_wit_6_2 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  (IntPtrArray2.full grid grid_rows rows )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= grid_rows) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= ((i + 1 ) * grid_cols )) ”
  &&  (IntPtrArray2.full grid grid_rows rows )
) \/
(
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  TT && emp 
|--
  “ (out <= ((i + 1 ) * grid_cols )) ”
  &&  emp
).

Definition max_fill_entail_wit_6_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (0 <= grid_rows)) (PreH3 : (grid_rows <= 100)) (PreH4 : (0 <= grid_cols)) (PreH5 : (grid_cols <= 100)) (PreH6 : (1 <= capacity)) (PreH7 : (capacity <= 10)) (PreH8 : (0 <= i)) (PreH9 : (i < grid_rows)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= grid_cols)) (PreH12 : (0 <= out)) (PreH13 : (out <= (i * grid_cols ))) (PreH14 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH15 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))),
  (out <= ((i + 1 ) * grid_cols ))
.

Definition max_fill_return_wit_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  (IntPtrArray2.full grid grid_rows rows )
|--
  (IntPtrArray2.full grid grid_rows rows )
.

Definition max_fill_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (row_ptr: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (0 <= i)) (PreH11 : (i < grid_rows)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= grid_cols)) (PreH14 : (0 <= out)) (PreH15 : (out <= (i * grid_cols ))) (PreH16 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH17 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH18 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH19 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH20 : (0 <= i)) (PreH21 : (i < grid_rows)) (PreH22 : (0 <= sum)) (PreH23 : (sum <= j)) (PreH24 : (0 <= out)) (PreH25 : (out <= (i * grid_cols ))),
  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
|--
  “ (j < grid_cols) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= grid_cols) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= grid_cols) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= j) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  (((row_ptr + (j * sizeof(INT)))) # Int  |-> (Znth j ((@Znth (@list Z)) (i) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) ((@Znth (@list Z)) (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows )
  **  (((grid + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Module Type VC_Correct.

Include int_ptr_array2_Strategy_Correct.

Axiom proof_of_max_fill_safety_wit_1 : max_fill_safety_wit_1.
Axiom proof_of_max_fill_safety_wit_2 : max_fill_safety_wit_2.
Axiom proof_of_max_fill_safety_wit_3 : max_fill_safety_wit_3.
Axiom proof_of_max_fill_safety_wit_4 : max_fill_safety_wit_4.
Axiom proof_of_max_fill_safety_wit_5 : max_fill_safety_wit_5.
Axiom proof_of_max_fill_safety_wit_6 : max_fill_safety_wit_6.
Axiom proof_of_max_fill_safety_wit_7 : max_fill_safety_wit_7.
Axiom proof_of_max_fill_safety_wit_8 : max_fill_safety_wit_8.
Axiom proof_of_max_fill_safety_wit_9 : max_fill_safety_wit_9.
Axiom proof_of_max_fill_safety_wit_10 : max_fill_safety_wit_10.
Axiom proof_of_max_fill_safety_wit_11 : max_fill_safety_wit_11.
Axiom proof_of_max_fill_safety_wit_12 : max_fill_safety_wit_12.
Axiom proof_of_max_fill_safety_wit_13 : max_fill_safety_wit_13.
Axiom proof_of_max_fill_safety_wit_14 : max_fill_safety_wit_14.
Axiom proof_of_max_fill_safety_wit_15 : max_fill_safety_wit_15.
Axiom proof_of_max_fill_safety_wit_16 : max_fill_safety_wit_16.
Axiom proof_of_max_fill_safety_wit_17 : max_fill_safety_wit_17.
Axiom proof_of_max_fill_safety_wit_18 : max_fill_safety_wit_18.
Axiom proof_of_max_fill_entail_wit_1 : max_fill_entail_wit_1.
Axiom proof_of_max_fill_entail_wit_2 : max_fill_entail_wit_2.
Axiom proof_of_max_fill_entail_wit_3 : max_fill_entail_wit_3.
Axiom proof_of_max_fill_entail_wit_4 : max_fill_entail_wit_4.
Axiom proof_of_max_fill_entail_wit_5 : max_fill_entail_wit_5.
Axiom proof_of_max_fill_entail_wit_6_1 : max_fill_entail_wit_6_1.
Axiom proof_of_max_fill_entail_wit_6_2 : max_fill_entail_wit_6_2.
Axiom proof_of_max_fill_return_wit_1 : max_fill_return_wit_1.
Axiom proof_of_max_fill_partial_solve_wit_1 : max_fill_partial_solve_wit_1.

End VC_Correct.
