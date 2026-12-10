From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.
From SimpleC.Verification Require Import array3_strategy_goal.
From SimpleC.Verification Require Import array3_strategy_proof.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.

Module Specs.
Module touch_graph_plane.
Definition default : naive_C_Rules.Spec ([ * struct "GraphBox"; i32], void)%ctype :=
  fun F =>
ALL (cubes: (@list (@list (@list Z)))),
HoareFun ([ * struct "GraphBox"; i32], void)%ctype
  (fun '((_ as box), (_ as layer)) =>
  (“ (0 <= layer) ”
  &&  “ (layer < 2) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )))
  (fun '((_ as box), (_ as layer)) (_ : unit) =>
  ((IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )))
  F.
End touch_graph_plane.
Module touch_graph_direct.
Definition default : naive_C_Rules.Spec ([ * struct "GraphBox"], void)%ctype :=
  fun F =>
ALL (cubes: (@list (@list (@list Z)))),
HoareFun ([ * struct "GraphBox"], void)%ctype
  (fun box =>
  (“ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )))
  (fun box (_ : unit) =>
  ((IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )))
  F.
End touch_graph_direct.
Module touch_plane.
Definition default : naive_C_Rules.Spec ([ * i32.[4]; i32; i32], void)%ctype :=
  fun F =>
ALL (plane_rows: (@list (@list Z))),
HoareFun ([ * i32.[4]; i32; i32], void)%ctype
  (fun '((_ as plane), ((_ as rows_count), (_ as cols_count))) =>
  (“ (rows_count = 3) ”
  &&  “ (cols_count = 4) ”
  &&  “ (((@Zlength (@list Z)) (plane_rows)) = 3) ”
  &&  (IntArray2.full plane 3 4 plane_rows )))
  (fun '((_ as plane), ((_ as rows_count), (_ as cols_count))) (_ : unit) =>
  ((IntArray2.full plane 3 4 plane_rows )))
  F.
End touch_plane.
End Specs.

Module FnPtrSpec.
Module touch_graph_plane.
Definition default : Assertion :=
  func_ptr_spec ( &( "touch_graph_plane" ) ) Specs.touch_graph_plane.default.
End touch_graph_plane.
Module touch_graph_direct.
Definition default : Assertion :=
  func_ptr_spec ( &( "touch_graph_direct" ) ) Specs.touch_graph_direct.default.
End touch_graph_direct.
Module touch_plane.
Definition default : Assertion :=
  func_ptr_spec ( &( "touch_plane" ) ) Specs.touch_plane.default.
End touch_plane.
End FnPtrSpec.

(*----- Function touch_plane -----*)

Definition touch_plane_safety_wit_1 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z)  (PreH1 : (rows_count = 3)) (PreH2 : (cols_count = 4)) (PreH3 : (((@Zlength (@list Z)) (plane_rows)) = 3)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "plane" ) )) # Ptr  |-> plane)
  **  ((( &( "rows_count" ) )) # Int  |-> rows_count)
  **  ((( &( "cols_count" ) )) # Int  |-> cols_count)
  **  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition touch_plane_safety_wit_2 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i <= 3)) (PreH3 : (rows_count = 3)) (PreH4 : (cols_count = 4)) (PreH5 : (((@Zlength (@list Z)) (plane_rows)) = 3)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "plane" ) )) # Ptr  |-> plane)
  **  ((( &( "rows_count" ) )) # Int  |-> rows_count)
  **  ((( &( "cols_count" ) )) # Int  |-> cols_count)
  **  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition touch_plane_safety_wit_3 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "plane" ) )) # Ptr  |-> plane)
  **  ((( &( "rows_count" ) )) # Int  |-> rows_count)
  **  ((( &( "cols_count" ) )) # Int  |-> cols_count)
  **  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition touch_plane_safety_wit_4 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (j: Z) (i: Z)  (PreH1 : (0 <= j)) (PreH2 : (j <= 4)) (PreH3 : (rows_count = 3)) (PreH4 : (cols_count = 4)) (PreH5 : (((@Zlength (@list Z)) (plane_rows)) = 3)) (PreH6 : (0 <= i)) (PreH7 : (i < 3)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "plane" ) )) # Ptr  |-> plane)
  **  ((( &( "rows_count" ) )) # Int  |-> rows_count)
  **  ((( &( "cols_count" ) )) # Int  |-> cols_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition touch_plane_safety_wit_5 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (j: Z) (i: Z)  (PreH1 : (j < 4)) (PreH2 : (0 <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)) (PreH7 : (0 <= i)) (PreH8 : (i < 3)),
  (IntArray2.full plane 3 4 plane_rows )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "plane" ) )) # Ptr  |-> plane)
  **  ((( &( "rows_count" ) )) # Int  |-> rows_count)
  **  ((( &( "cols_count" ) )) # Int  |-> cols_count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition touch_plane_safety_wit_6 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (j: Z) (i: Z)  (PreH1 : (j < 4)) (PreH2 : (0 <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)) (PreH7 : (0 <= i)) (PreH8 : (i < 3)),
  (IntArray2.full plane 3 4 plane_rows )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "plane" ) )) # Ptr  |-> plane)
  **  ((( &( "rows_count" ) )) # Int  |-> rows_count)
  **  ((( &( "cols_count" ) )) # Int  |-> cols_count)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition touch_plane_safety_wit_7 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (j: Z) (i: Z)  (PreH1 : (j >= 4)) (PreH2 : (0 <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)) (PreH7 : (0 <= i)) (PreH8 : (i < 3)),
  ((( &( "plane" ) )) # Ptr  |-> plane)
  **  ((( &( "rows_count" ) )) # Int  |-> rows_count)
  **  ((( &( "cols_count" ) )) # Int  |-> cols_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full plane 3 4 plane_rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition touch_plane_safety_wit_8 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (j: Z) (i: Z)  (PreH1 : (j >= 4)) (PreH2 : (0 <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)) (PreH7 : (0 <= i)) (PreH8 : (i < 3)),
  ((( &( "plane" ) )) # Ptr  |-> plane)
  **  ((( &( "rows_count" ) )) # Int  |-> rows_count)
  **  ((( &( "cols_count" ) )) # Int  |-> cols_count)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition touch_plane_entail_wit_1 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z)  (PreH1 : (rows_count = 3)) (PreH2 : (cols_count = 4)) (PreH3 : (((@Zlength (@list Z)) (plane_rows)) = 3)),
  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 3) ”
  &&  “ (rows_count = 3) ”
  &&  “ (cols_count = 4) ”
  &&  “ (((@Zlength (@list Z)) (plane_rows)) = 3) ”
  &&  (IntArray2.full plane 3 4 plane_rows )
.

Definition touch_plane_entail_wit_2 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)),
  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 4) ”
  &&  “ (rows_count = 3) ”
  &&  “ (cols_count = 4) ”
  &&  “ (((@Zlength (@list Z)) (plane_rows)) = 3) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  (IntArray2.full plane 3 4 plane_rows )
.

Definition touch_plane_entail_wit_3 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (j: Z) (i: Z)  (PreH1 : (j < 4)) (PreH2 : (0 <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)) (PreH7 : (0 <= i)) (PreH8 : (i < 3)),
  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 4) ”
  &&  “ (rows_count = 3) ”
  &&  “ (cols_count = 4) ”
  &&  “ (((@Zlength (@list Z)) (plane_rows)) = 3) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  (IntArray2.full plane 3 4 plane_rows )
.

Definition touch_plane_entail_wit_4 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (j: Z) (i: Z)  (PreH1 : (j >= 4)) (PreH2 : (0 <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)) (PreH7 : (0 <= i)) (PreH8 : (i < 3)),
  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 3) ”
  &&  “ (rows_count = 3) ”
  &&  “ (cols_count = 4) ”
  &&  “ (((@Zlength (@list Z)) (plane_rows)) = 3) ”
  &&  (IntArray2.full plane 3 4 plane_rows )
.

Definition touch_plane_return_wit_1 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (i: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)),
  (IntArray2.full plane 3 4 plane_rows )
|--
  (IntArray2.full plane 3 4 plane_rows )
.

Definition touch_plane_partial_solve_wit_1 :=
forall (plane_rows: (@list (@list Z))) (plane: Z) (rows_count: Z) (cols_count: Z) (j: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (j < 4)) (PreH2 : (0 <= j)) (PreH3 : (j <= 4)) (PreH4 : (rows_count = 3)) (PreH5 : (cols_count = 4)) (PreH6 : (((@Zlength (@list Z)) (plane_rows)) = 3)) (PreH7 : (0 <= i)) (PreH8 : (i < 3)),
  (IntArray2.full plane 3 4 plane_rows )
|--
  “ (j < 4) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 4) ”
  &&  “ (rows_count = 3) ”
  &&  “ (cols_count = 4) ”
  &&  “ (((@Zlength (@list Z)) (plane_rows)) = 3) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  ((((plane + (i * (4 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i plane_rows inhabitant)) (0)))
  **  (IntArray.missing_i (plane + (i * (4 * sizeof(INT)))) j 0 4 (Znth i plane_rows inhabitant) )
  **  (IntArray2.missing_i plane i 0 3 4 plane_rows )
.

(*----- Function touch_graph_direct -----*)

Definition touch_graph_direct_safety_wit_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z)  (PreH1 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition touch_graph_direct_safety_wit_2 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i <= 2)) (PreH3 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition touch_graph_direct_safety_wit_3 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (i: Z)  (PreH1 : (i < 2)) (PreH2 : (0 <= i)) (PreH3 : (i <= 2)) (PreH4 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition touch_graph_direct_safety_wit_4 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (j: Z) (i: Z)  (PreH1 : (0 <= j)) (PreH2 : (j <= 3)) (PreH3 : (0 <= i)) (PreH4 : (i < 2)) (PreH5 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition touch_graph_direct_safety_wit_5 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (j: Z) (i: Z)  (PreH1 : (j < 3)) (PreH2 : (0 <= j)) (PreH3 : (j <= 3)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition touch_graph_direct_safety_wit_6 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (k: Z) (i: Z) (j: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= 4)) (PreH3 : (0 <= i)) (PreH4 : (i < 2)) (PreH5 : (0 <= j)) (PreH6 : (j < 3)) (PreH7 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition touch_graph_direct_safety_wit_7 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (k: Z) (i: Z) (j: Z)  (PreH1 : (k < 4)) (PreH2 : (0 <= k)) (PreH3 : (k <= 4)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (0 <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "box" ) )) # Ptr  |-> box)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition touch_graph_direct_safety_wit_8 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (k: Z) (i: Z) (j: Z)  (PreH1 : (k < 4)) (PreH2 : (0 <= k)) (PreH3 : (k <= 4)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (0 <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "box" ) )) # Ptr  |-> box)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition touch_graph_direct_safety_wit_9 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (k: Z) (i: Z) (j: Z)  (PreH1 : (k >= 4)) (PreH2 : (0 <= k)) (PreH3 : (k <= 4)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (0 <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition touch_graph_direct_safety_wit_10 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (k: Z) (i: Z) (j: Z)  (PreH1 : (k >= 4)) (PreH2 : (0 <= k)) (PreH3 : (k <= 4)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (0 <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition touch_graph_direct_safety_wit_11 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (j: Z) (i: Z)  (PreH1 : (j >= 3)) (PreH2 : (0 <= j)) (PreH3 : (j <= 3)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition touch_graph_direct_safety_wit_12 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (j: Z) (i: Z)  (PreH1 : (j >= 3)) (PreH2 : (0 <= j)) (PreH3 : (j <= 3)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition touch_graph_direct_entail_wit_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z)  (PreH1 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
.

Definition touch_graph_direct_entail_wit_2 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (i: Z)  (PreH1 : (i < 2)) (PreH2 : (0 <= i)) (PreH3 : (i <= 2)) (PreH4 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 3) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 2) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
.

Definition touch_graph_direct_entail_wit_3 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (j: Z) (i: Z)  (PreH1 : (j < 3)) (PreH2 : (0 <= j)) (PreH3 : (j <= 3)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 4) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 2) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
.

Definition touch_graph_direct_entail_wit_4 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (k: Z) (i: Z) (j: Z)  (PreH1 : (k < 4)) (PreH2 : (0 <= k)) (PreH3 : (k <= 4)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (0 <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= 4) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 2) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
.

Definition touch_graph_direct_entail_wit_5 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (k: Z) (i: Z) (j: Z)  (PreH1 : (k >= 4)) (PreH2 : (0 <= k)) (PreH3 : (k <= 4)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (0 <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 3) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 2) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
.

Definition touch_graph_direct_entail_wit_6 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (j: Z) (i: Z)  (PreH1 : (j >= 3)) (PreH2 : (0 <= j)) (PreH3 : (j <= 3)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 2) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
.

Definition touch_graph_direct_return_wit_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (i: Z)  (PreH1 : (i >= 2)) (PreH2 : (0 <= i)) (PreH3 : (i <= 2)) (PreH4 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
.

Definition touch_graph_direct_partial_solve_wit_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (k < 4)) (PreH2 : (0 <= k)) (PreH3 : (k <= 4)) (PreH4 : (0 <= i)) (PreH5 : (i < 2)) (PreH6 : (0 <= j)) (PreH7 : (j < 3)) (PreH8 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (k < 4) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 4) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 2) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (((((&((box)  # "GraphBox" ->ₛ "graph") + (i * (3 * (4 * sizeof(INT))))) + (j * (4 * sizeof(INT)))) + (k * sizeof(INT)))) # Int  |-> ((@Znth Z) (k) ((Znth j (Znth i cubes inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((&((box)  # "GraphBox" ->ₛ "graph") + (i * (3 * (4 * sizeof(INT))))) + (j * (4 * sizeof(INT)))) k 0 4 (Znth j (Znth i cubes inhabitant) inhabitant) )
  **  (IntArray2.missing_i (&((box)  # "GraphBox" ->ₛ "graph") + (i * (3 * (4 * sizeof(INT))))) j 0 3 4 (Znth i cubes inhabitant) )
  **  (IntArray3.missing_i &((box)  # "GraphBox" ->ₛ "graph") i 0 2 3 4 cubes )
.

(*----- Function touch_graph_plane -----*)

Definition touch_graph_plane_safety_wit_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (layer: Z)  (PreH1 : (0 <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "plane" ) )) # Ptr  |->_)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((( &( "layer" ) )) # Int  |-> layer)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition touch_graph_plane_safety_wit_2 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (layer: Z)  (PreH1 : (0 <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "plane" ) )) # Ptr  |-> ((&((box)  # "GraphBox" ->ₛ "graph") + (layer * (3 * (4 * sizeof(INT))))) + (0 * (4 * sizeof(INT)))))
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((( &( "layer" ) )) # Int  |-> layer)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition touch_graph_plane_safety_wit_3 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (layer: Z)  (PreH1 : (0 <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "plane" ) )) # Ptr  |-> ((&((box)  # "GraphBox" ->ₛ "graph") + (layer * (3 * (4 * sizeof(INT))))) + (0 * (4 * sizeof(INT)))))
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((( &( "layer" ) )) # Int  |-> layer)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition touch_graph_plane_return_wit_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (layer: Z)  (PreH1 : (0 <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
.

Definition touch_graph_plane_partial_solve_wit_1_pure :=
(
forall (cubes: (@list (@list (@list Z)))) (box: Z) (layer: Z)  `(Inhabited (@list (@list Z))) (PreH1 : (0 <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "plane" ) )) # Ptr  |-> ((&((box)  # "GraphBox" ->ₛ "graph") + (layer * (3 * (4 * sizeof(INT))))) + (0 * (4 * sizeof(INT)))))
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((( &( "layer" ) )) # Int  |-> layer)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (((@Zlength (@list Z)) ((Znth layer cubes inhabitant))) = 3) ”
) \/
(
forall (cubes: (@list (@list (@list Z)))) (box: Z) (layer: Z)  `(Inhabited (@list (@list Z))) (PreH1 : (layer <= INT_MAX)) (PreH2 : (layer >= INT_MIN)) (PreH3 : (0 <= layer)) (PreH4 : (layer < 2)) (PreH5 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "plane" ) )) # Ptr  |-> ((&((box)  # "GraphBox" ->ₛ "graph") + (layer * (3 * (4 * sizeof(INT))))) + (0 * (4 * sizeof(INT)))))
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((( &( "layer" ) )) # Int  |-> layer)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (((@Zlength (@list Z)) ((Znth layer cubes inhabitant))) = 3) ”
).

Definition touch_graph_plane_partial_solve_wit_1_pure_split_goal_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (layer: Z)  `(Inhabited (@list (@list Z))) (PreH1 : (layer <= INT_MAX)) (PreH2 : (layer >= INT_MIN)) (PreH3 : (0 <= layer)) (PreH4 : (layer < 2)) (PreH5 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "plane" ) )) # Ptr  |-> ((&((box)  # "GraphBox" ->ₛ "graph") + (layer * (3 * (4 * sizeof(INT))))) + (0 * (4 * sizeof(INT)))))
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  ((( &( "layer" ) )) # Int  |-> layer)
  **  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (((@Zlength (@list Z)) ((Znth layer cubes inhabitant))) = 3) ”
.

Definition touch_graph_plane_partial_solve_wit_1_aux :=
forall (cubes: (@list (@list (@list Z)))) (box: Z) (layer: Z)  `(Inhabited (@list (@list Z))) (PreH1 : (0 <= layer)) (PreH2 : (layer < 2)) (PreH3 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &((box)  # "GraphBox" ->ₛ "graph") 2 3 4 cubes )
|--
  “ (3 = 3) ”
  &&  “ (4 = 4) ”
  &&  “ (((@Zlength (@list Z)) ((Znth layer cubes inhabitant))) = 3) ”
  &&  “ (0 <= layer) ”
  &&  “ (layer < 2) ”
  &&  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (IntArray2.full ((&((box)  # "GraphBox" ->ₛ "graph") + (layer * (3 * (4 * sizeof(INT))))) + (0 * (4 * sizeof(INT)))) 3 4 (Znth layer cubes inhabitant) )
  **  (IntArray3.missing_i &((box)  # "GraphBox" ->ₛ "graph") layer 0 2 3 4 cubes )
.

Definition touch_graph_plane_partial_solve_wit_1 := touch_graph_plane_partial_solve_wit_1_pure -> touch_graph_plane_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include array3_Strategy_Correct.
Include array2_Strategy_Correct.

Axiom proof_of_touch_plane_safety_wit_1 : touch_plane_safety_wit_1.
Axiom proof_of_touch_plane_safety_wit_2 : touch_plane_safety_wit_2.
Axiom proof_of_touch_plane_safety_wit_3 : touch_plane_safety_wit_3.
Axiom proof_of_touch_plane_safety_wit_4 : touch_plane_safety_wit_4.
Axiom proof_of_touch_plane_safety_wit_5 : touch_plane_safety_wit_5.
Axiom proof_of_touch_plane_safety_wit_6 : touch_plane_safety_wit_6.
Axiom proof_of_touch_plane_safety_wit_7 : touch_plane_safety_wit_7.
Axiom proof_of_touch_plane_safety_wit_8 : touch_plane_safety_wit_8.
Axiom proof_of_touch_plane_entail_wit_1 : touch_plane_entail_wit_1.
Axiom proof_of_touch_plane_entail_wit_2 : touch_plane_entail_wit_2.
Axiom proof_of_touch_plane_entail_wit_3 : touch_plane_entail_wit_3.
Axiom proof_of_touch_plane_entail_wit_4 : touch_plane_entail_wit_4.
Axiom proof_of_touch_plane_return_wit_1 : touch_plane_return_wit_1.
Axiom proof_of_touch_plane_partial_solve_wit_1 : touch_plane_partial_solve_wit_1.
Axiom proof_of_touch_graph_direct_safety_wit_1 : touch_graph_direct_safety_wit_1.
Axiom proof_of_touch_graph_direct_safety_wit_2 : touch_graph_direct_safety_wit_2.
Axiom proof_of_touch_graph_direct_safety_wit_3 : touch_graph_direct_safety_wit_3.
Axiom proof_of_touch_graph_direct_safety_wit_4 : touch_graph_direct_safety_wit_4.
Axiom proof_of_touch_graph_direct_safety_wit_5 : touch_graph_direct_safety_wit_5.
Axiom proof_of_touch_graph_direct_safety_wit_6 : touch_graph_direct_safety_wit_6.
Axiom proof_of_touch_graph_direct_safety_wit_7 : touch_graph_direct_safety_wit_7.
Axiom proof_of_touch_graph_direct_safety_wit_8 : touch_graph_direct_safety_wit_8.
Axiom proof_of_touch_graph_direct_safety_wit_9 : touch_graph_direct_safety_wit_9.
Axiom proof_of_touch_graph_direct_safety_wit_10 : touch_graph_direct_safety_wit_10.
Axiom proof_of_touch_graph_direct_safety_wit_11 : touch_graph_direct_safety_wit_11.
Axiom proof_of_touch_graph_direct_safety_wit_12 : touch_graph_direct_safety_wit_12.
Axiom proof_of_touch_graph_direct_entail_wit_1 : touch_graph_direct_entail_wit_1.
Axiom proof_of_touch_graph_direct_entail_wit_2 : touch_graph_direct_entail_wit_2.
Axiom proof_of_touch_graph_direct_entail_wit_3 : touch_graph_direct_entail_wit_3.
Axiom proof_of_touch_graph_direct_entail_wit_4 : touch_graph_direct_entail_wit_4.
Axiom proof_of_touch_graph_direct_entail_wit_5 : touch_graph_direct_entail_wit_5.
Axiom proof_of_touch_graph_direct_entail_wit_6 : touch_graph_direct_entail_wit_6.
Axiom proof_of_touch_graph_direct_return_wit_1 : touch_graph_direct_return_wit_1.
Axiom proof_of_touch_graph_direct_partial_solve_wit_1 : touch_graph_direct_partial_solve_wit_1.
Axiom proof_of_touch_graph_plane_safety_wit_1 : touch_graph_plane_safety_wit_1.
Axiom proof_of_touch_graph_plane_safety_wit_2 : touch_graph_plane_safety_wit_2.
Axiom proof_of_touch_graph_plane_safety_wit_3 : touch_graph_plane_safety_wit_3.
Axiom proof_of_touch_graph_plane_return_wit_1 : touch_graph_plane_return_wit_1.
Axiom proof_of_touch_graph_plane_partial_solve_wit_1_pure : touch_graph_plane_partial_solve_wit_1_pure.
Axiom proof_of_touch_graph_plane_partial_solve_wit_1 : touch_graph_plane_partial_solve_wit_1.

End VC_Correct.
