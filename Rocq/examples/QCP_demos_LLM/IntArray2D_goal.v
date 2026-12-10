From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.

Module Specs.
Module max_fill_array2.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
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
  &&  (IntArray2.full grid grid_rows grid_cols rows )))
  (fun '((_ as grid), ((_ as grid_rows), ((_ as grid_cols), (_ as capacity)))) retval =>
  ((IntArray2.full grid grid_rows grid_cols rows )))
  F.
End max_fill_array2.
End Specs.

Module FnPtrSpec.
Module max_fill_array2.
Definition default : Assertion :=
  func_ptr_spec ( &( "max_fill_array2" ) ) Specs.max_fill_array2.default.
End max_fill_array2.
End FnPtrSpec.

(*----- Function max_fill_array2 -----*)

Definition max_fill_array2_safety_wit_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : (0 <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < grid_rows)) -> (((@Zlength Z) ((Znth i rows inhabitant))) = grid_cols))) (PreH9 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < grid_rows)) /\ (0 <= j)) /\ (j < grid_cols)) -> ((0 <= (Znth j (Znth i rows inhabitant) 0)) /\ ((Znth j (Znth i rows inhabitant) 0) <= 1)))),
  ((( &( "out" ) )) # Int  |->_)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_array2_safety_wit_2 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : (0 <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < grid_rows)) -> (((@Zlength Z) ((Znth i rows inhabitant))) = grid_cols))) (PreH9 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < grid_rows)) /\ (0 <= j)) /\ (j < grid_cols)) -> ((0 <= (Znth j (Znth i rows inhabitant) 0)) /\ ((Znth j (Znth i rows inhabitant) 0) <= 1)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_array2_safety_wit_3 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_array2_safety_wit_4 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_array2_safety_wit_5 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) ))
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition max_fill_array2_safety_wit_6 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) ))
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_array2_safety_wit_7 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) )) ”
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) )) ”
).

Definition max_fill_array2_safety_wit_7_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition max_fill_array2_safety_wit_7_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((INT_MIN) <= (sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) )) ”
.

Definition max_fill_array2_safety_wit_8 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((i * grid_cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * grid_cols )) ”
.

Definition max_fill_array2_safety_wit_9 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition max_fill_array2_safety_wit_10 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) )) ”
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) )) ”
).

Definition max_fill_array2_safety_wit_10_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= INT_MAX) ”
.

Definition max_fill_array2_safety_wit_10_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((INT_MIN) <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) )) ”
.

Definition max_fill_array2_safety_wit_11 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((((sum - 1 ) ÷ capacity ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((sum - 1 ) ÷ capacity ) + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((((sum - 1 ) ÷ capacity ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((sum - 1 ) ÷ capacity ) + 1 )) ”
).

Definition max_fill_array2_safety_wit_11_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((((sum - 1 ) ÷ capacity ) + 1 ) <= INT_MAX) ”
.

Definition max_fill_array2_safety_wit_11_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((INT_MIN) <= (((sum - 1 ) ÷ capacity ) + 1 )) ”
.

Definition max_fill_array2_safety_wit_12 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (((sum - 1 ) <> (INT_MIN)) \/ (capacity <> (-1))) ”
  &&  “ (capacity <> 0) ”
.

Definition max_fill_array2_safety_wit_13 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((sum - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum - 1 )) ”
.

Definition max_fill_array2_safety_wit_14 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_array2_safety_wit_15 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_array2_safety_wit_16 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + (((sum - 1 ) ÷ capacity ) + 1 ) ))
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition max_fill_array2_safety_wit_17 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + (((sum - 1 ) ÷ capacity ) + 1 ) ))
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_array2_safety_wit_18 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition max_fill_array2_safety_wit_19 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((( &( "grid_rows" ) )) # Int  |-> grid_rows)
  **  ((( &( "grid_cols" ) )) # Int  |-> grid_cols)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition max_fill_array2_entail_wit_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= grid_rows)) (PreH2 : (grid_rows <= 100)) (PreH3 : (0 <= grid_cols)) (PreH4 : (grid_cols <= 100)) (PreH5 : (1 <= capacity)) (PreH6 : (capacity <= 10)) (PreH7 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < grid_rows)) -> (((@Zlength Z) ((Znth i rows inhabitant))) = grid_cols))) (PreH9 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < grid_rows)) /\ (0 <= j)) /\ (j < grid_cols)) -> ((0 <= (Znth j (Znth i rows inhabitant) 0)) /\ ((Znth j (Znth i rows inhabitant) 0) <= 1)))),
  (IntArray2.full grid grid_rows grid_cols rows )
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
  &&  (IntArray2.full grid grid_rows grid_cols rows )
.

Definition max_fill_array2_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  (IntArray2.full grid grid_rows grid_cols rows )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  (IntArray2.full grid grid_rows grid_cols rows )
) \/
(
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  TT && emp 
|--
  “ (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols) ”
  &&  emp
).

Definition max_fill_array2_entail_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (i < grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)
.

Definition max_fill_array2_entail_wit_3 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
|--
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= grid_cols) ”
  &&  “ (0 <= grid_rows) ”
  &&  “ (grid_rows <= 100) ”
  &&  “ (0 <= grid_cols) ”
  &&  “ (grid_cols <= 100) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 10) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = grid_rows) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1))) ”
  &&  “ (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols) ”
  &&  “ (0 <= i) ”
  &&  “ (i < grid_rows) ”
  &&  “ (0 <= (sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) )) ”
  &&  “ ((sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) ) <= (j + 1 )) ”
  &&  “ (0 <= out) ”
  &&  “ (out <= (i * grid_cols )) ”
  &&  (IntArray2.full grid grid_rows grid_cols rows )
) \/
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (j < grid_cols)) (PreH4 : (0 <= j)) (PreH5 : (j <= grid_cols)) (PreH6 : (0 <= grid_rows)) (PreH7 : (grid_rows <= 100)) (PreH8 : (0 <= grid_cols)) (PreH9 : (grid_cols <= 100)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 10)) (PreH12 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH15 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH16 : (0 <= i)) (PreH17 : (i < grid_rows)) (PreH18 : (0 <= sum)) (PreH19 : (sum <= j)) (PreH20 : (0 <= out)) (PreH21 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
|--
  “ ((sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) ) <= (j + 1 )) ”
  &&  “ (0 <= (sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) )) ”
  &&  (IntArray2.full grid grid_rows grid_cols rows )
).

Definition max_fill_array2_entail_wit_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (j < grid_cols)) (PreH4 : (0 <= j)) (PreH5 : (j <= grid_cols)) (PreH6 : (0 <= grid_rows)) (PreH7 : (grid_rows <= 100)) (PreH8 : (0 <= grid_cols)) (PreH9 : (grid_cols <= 100)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 10)) (PreH12 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH15 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH16 : (0 <= i)) (PreH17 : (i < grid_rows)) (PreH18 : (0 <= sum)) (PreH19 : (sum <= j)) (PreH20 : (0 <= out)) (PreH21 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
|--
  “ ((sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) ) <= (j + 1 )) ”
.

Definition max_fill_array2_entail_wit_3_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (j < grid_cols)) (PreH4 : (0 <= j)) (PreH5 : (j <= grid_cols)) (PreH6 : (0 <= grid_rows)) (PreH7 : (grid_rows <= 100)) (PreH8 : (0 <= grid_cols)) (PreH9 : (grid_cols <= 100)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 10)) (PreH12 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH15 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH16 : (0 <= i)) (PreH17 : (i < grid_rows)) (PreH18 : (0 <= sum)) (PreH19 : (sum <= j)) (PreH20 : (0 <= out)) (PreH21 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
|--
  “ (0 <= (sum + ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) )) ”
.

Definition max_fill_array2_entail_wit_3_split_goal_spatial :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (j < grid_cols)) (PreH4 : (0 <= j)) (PreH5 : (j <= grid_cols)) (PreH6 : (0 <= grid_rows)) (PreH7 : (grid_rows <= 100)) (PreH8 : (0 <= grid_cols)) (PreH9 : (grid_cols <= 100)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 10)) (PreH12 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH13 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH15 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH16 : (0 <= i)) (PreH17 : (i < grid_rows)) (PreH18 : (0 <= sum)) (PreH19 : (sum <= j)) (PreH20 : (0 <= out)) (PreH21 : (out <= (i * grid_cols ))),
  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
|--
  (IntArray2.full grid grid_rows grid_cols rows )
.

Definition max_fill_array2_entail_wit_4_1 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  (IntArray2.full grid grid_rows grid_cols rows )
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
  &&  (IntArray2.full grid grid_rows grid_cols rows )
) \/
(
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  TT && emp 
|--
  “ ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= ((i + 1 ) * grid_cols )) ”
  &&  “ (0 <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) )) ”
  &&  emp
).

Definition max_fill_array2_entail_wit_4_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  ((out + (((sum - 1 ) ÷ capacity ) + 1 ) ) <= ((i + 1 ) * grid_cols ))
.

Definition max_fill_array2_entail_wit_4_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum > 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  (0 <= (out + (((sum - 1 ) ÷ capacity ) + 1 ) ))
.

Definition max_fill_array2_entail_wit_4_2 :=
(
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  (IntArray2.full grid grid_rows grid_cols rows )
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
  &&  (IntArray2.full grid grid_rows grid_cols rows )
) \/
(
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  TT && emp 
|--
  “ (out <= ((i + 1 ) * grid_cols )) ”
  &&  emp
).

Definition max_fill_array2_entail_wit_4_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (sum <= 0)) (PreH2 : (j >= grid_cols)) (PreH3 : (0 <= j)) (PreH4 : (j <= grid_cols)) (PreH5 : (0 <= grid_rows)) (PreH6 : (grid_rows <= 100)) (PreH7 : (0 <= grid_cols)) (PreH8 : (grid_cols <= 100)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 10)) (PreH11 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH14 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH15 : (0 <= i)) (PreH16 : (i < grid_rows)) (PreH17 : (0 <= sum)) (PreH18 : (sum <= j)) (PreH19 : (0 <= out)) (PreH20 : (out <= (i * grid_cols ))),
  (out <= ((i + 1 ) * grid_cols ))
.

Definition max_fill_array2_return_wit_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (i: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= grid_rows)) (PreH2 : (0 <= i)) (PreH3 : (i <= grid_rows)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (0 <= out)) (PreH14 : (out <= (i * grid_cols ))),
  (IntArray2.full grid grid_rows grid_cols rows )
|--
  (IntArray2.full grid grid_rows grid_cols rows )
.

Definition max_fill_array2_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (grid: Z) (grid_rows: Z) (grid_cols: Z) (capacity: Z) (j: Z) (i: Z) (sum: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (j < grid_cols)) (PreH2 : (0 <= j)) (PreH3 : (j <= grid_cols)) (PreH4 : (0 <= grid_rows)) (PreH5 : (grid_rows <= 100)) (PreH6 : (0 <= grid_cols)) (PreH7 : (grid_cols <= 100)) (PreH8 : (1 <= capacity)) (PreH9 : (capacity <= 10)) (PreH10 : (((@Zlength (@list Z)) (rows)) = grid_rows)) (PreH11 : forall (r : Z), (((0 <= r) /\ (r < grid_rows)) -> (((@Zlength Z) ((Znth r rows inhabitant))) = grid_cols))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < grid_rows)) /\ (0 <= c)) /\ (c < grid_cols)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 1)))) (PreH13 : (((@Zlength Z) (((@Znth (@list Z)) (i) (rows) ((@nil Z))))) = grid_cols)) (PreH14 : (0 <= i)) (PreH15 : (i < grid_rows)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (0 <= out)) (PreH19 : (out <= (i * grid_cols ))),
  (IntArray2.full grid grid_rows grid_cols rows )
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
  &&  (((grid + (((i * grid_cols ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((i * grid_cols ) * sizeof(INT))) j 0 grid_cols (Znth i rows inhabitant) )
  **  (IntArray2.missing_i grid i 0 grid_rows grid_cols rows )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_max_fill_array2_safety_wit_1 : max_fill_array2_safety_wit_1.
Axiom proof_of_max_fill_array2_safety_wit_2 : max_fill_array2_safety_wit_2.
Axiom proof_of_max_fill_array2_safety_wit_3 : max_fill_array2_safety_wit_3.
Axiom proof_of_max_fill_array2_safety_wit_4 : max_fill_array2_safety_wit_4.
Axiom proof_of_max_fill_array2_safety_wit_5 : max_fill_array2_safety_wit_5.
Axiom proof_of_max_fill_array2_safety_wit_6 : max_fill_array2_safety_wit_6.
Axiom proof_of_max_fill_array2_safety_wit_7 : max_fill_array2_safety_wit_7.
Axiom proof_of_max_fill_array2_safety_wit_8 : max_fill_array2_safety_wit_8.
Axiom proof_of_max_fill_array2_safety_wit_9 : max_fill_array2_safety_wit_9.
Axiom proof_of_max_fill_array2_safety_wit_10 : max_fill_array2_safety_wit_10.
Axiom proof_of_max_fill_array2_safety_wit_11 : max_fill_array2_safety_wit_11.
Axiom proof_of_max_fill_array2_safety_wit_12 : max_fill_array2_safety_wit_12.
Axiom proof_of_max_fill_array2_safety_wit_13 : max_fill_array2_safety_wit_13.
Axiom proof_of_max_fill_array2_safety_wit_14 : max_fill_array2_safety_wit_14.
Axiom proof_of_max_fill_array2_safety_wit_15 : max_fill_array2_safety_wit_15.
Axiom proof_of_max_fill_array2_safety_wit_16 : max_fill_array2_safety_wit_16.
Axiom proof_of_max_fill_array2_safety_wit_17 : max_fill_array2_safety_wit_17.
Axiom proof_of_max_fill_array2_safety_wit_18 : max_fill_array2_safety_wit_18.
Axiom proof_of_max_fill_array2_safety_wit_19 : max_fill_array2_safety_wit_19.
Axiom proof_of_max_fill_array2_entail_wit_1 : max_fill_array2_entail_wit_1.
Axiom proof_of_max_fill_array2_entail_wit_2 : max_fill_array2_entail_wit_2.
Axiom proof_of_max_fill_array2_entail_wit_3 : max_fill_array2_entail_wit_3.
Axiom proof_of_max_fill_array2_entail_wit_4_1 : max_fill_array2_entail_wit_4_1.
Axiom proof_of_max_fill_array2_entail_wit_4_2 : max_fill_array2_entail_wit_4_2.
Axiom proof_of_max_fill_array2_return_wit_1 : max_fill_array2_return_wit_1.
Axiom proof_of_max_fill_array2_partial_solve_wit_1 : max_fill_array2_partial_solve_wit_1.

End VC_Correct.
