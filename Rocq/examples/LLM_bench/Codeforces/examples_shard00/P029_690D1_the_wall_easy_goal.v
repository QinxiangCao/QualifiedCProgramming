From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8.[105]; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (grid_data: (@list (@list Z))),
ALL (grid_mem: (@list (@list (@option Z)))),
HoareFun ([ * i8.[105]; i32; i32], i32)%ctype
  (fun '((_ as grid), ((_ as r), (_ as c))) =>
  (“ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (((@Zlength (@list Z)) (grid_data)) = r) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < r)) -> (((@Zlength Z) ((Znth i grid_data inhabitant))) = c)) ”
  &&  “ forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < r)) /\ (0 <= j)) /\ (j < c)) -> ((((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 66) \/ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 46))) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )))
  (fun '((_ as grid), ((_ as r), (_ as c))) retval =>
  (“ (Spec r c grid_data retval ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )))
  F.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (@list Z)) (grid_data)) = r)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((@Zlength Z) ((Znth i grid_data inhabitant))) = c))) (PreH7 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < r)) /\ (0 <= j)) /\ (j < c)) -> ((((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 66) \/ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 46)))) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "occupied" ) ) 100 ((@repeat_Z Z) (0) (100)) )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i < r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (Pre r c grid_data )) (PreH6 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : (0 <= i)) (PreH9 : (i < r)) (PreH10 : (0 <= j)) (PreH11 : (j < c)) (PreH12 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH13 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH14 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((((grid + (i * (105 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> cell)
  **  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (66 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 66) ”
.

Definition solver_safety_wit_4 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((((grid + (i * (105 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> cell)
  **  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )),
  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )),
  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (Pre r c grid_data )) (PreH6 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : (0 <= i)) (PreH9 : (i < r)) (PreH10 : (0 <= j)) (PreH11 : (j < c)) (PreH12 : (WallColumnsDuringRow grid_data i (j + 1 ) occupied_data )),
  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (Pre r c grid_data )) (PreH6 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : (0 <= i)) (PreH9 : (i < r)) (PreH10 : (0 <= j)) (PreH11 : (j < c)) (PreH12 : (WallColumnsDuringRow grid_data i (j + 1 ) occupied_data )),
  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  ((( &( "segments" ) )) # Int  |->_)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "segments" ) )) # Int  |-> 0)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth j occupied_data 0) <> 0)) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data )) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : (0 <= j)) (PreH11 : (j <= c)) (PreH12 : (0 <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH15 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j <> 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j <> 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) = 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ ((segments + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (segments + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) = 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ ((segments + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (segments + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) = 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> (segments + 1 ))
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) = 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> (segments + 1 ))
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> (segments + 1 ))
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> (segments + 1 ))
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth j occupied_data 0) = 0)) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data )) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : (0 <= j)) (PreH11 : (j <= c)) (PreH12 : (0 <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH15 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth j occupied_data 0) = 0)) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data )) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : (0 <= j)) (PreH11 : (j <= c)) (PreH12 : (0 <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH15 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) <> 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) <> 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "segments" ) )) # Int  |-> segments)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (@list Z)) (grid_data)) = r)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((@Zlength Z) ((Znth i grid_data inhabitant))) = c))) (PreH7 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < r)) /\ (0 <= j)) /\ (j < c)) -> ((((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 66) \/ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 46)))) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (IntArray.full ( &( "occupied" ) ) 100 ((@repeat_Z Z) (0) (100)) )
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  EX (occupied_data: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= r) ”
  &&  “ (WallColumnsAfterRows grid_data 0 occupied_data ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (@list Z)) (grid_data)) = r)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((@Zlength Z) ((Znth i grid_data inhabitant))) = c))) (PreH7 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < r)) /\ (0 <= j)) /\ (j < c)) -> ((((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 66) \/ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 46)))) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  TT && emp 
|--
  “ (WallColumnsAfterRows grid_data 0 ((@repeat_Z Z) (0) (100)) ) ”
  &&  “ (Pre r c grid_data ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (@list Z)) (grid_data)) = r)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((@Zlength Z) ((Znth i grid_data inhabitant))) = c))) (PreH7 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < r)) /\ (0 <= j)) /\ (j < c)) -> ((((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 66) \/ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 46)))) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (WallColumnsAfterRows grid_data 0 ((@repeat_Z Z) (0) (100)) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (((@Zlength (@list Z)) (grid_data)) = r)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((@Zlength Z) ((Znth i grid_data inhabitant))) = c))) (PreH7 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < r)) /\ (0 <= j)) /\ (j < c)) -> ((((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 66) \/ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)) = 46)))) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (j : Z), (((0 <= j) /\ (j < c)) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (Pre r c grid_data )
.

Definition solver_entail_wit_2 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i < r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < r) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= c) ”
  &&  “ (WallColumnsDuringRow grid_data i 0 occupied_data_2 ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i < r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  TT && emp 
|--
  “ (WallColumnsDuringRow grid_data i 0 occupied_data ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i < r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  (WallColumnsDuringRow grid_data i 0 occupied_data )
.

Definition solver_entail_wit_3 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < r)) (PreH3 : (0 <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data )) (PreH12 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH14 : (0 <= i)) (PreH15 : (i < r)) (PreH16 : (0 <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data )),
  (CharArray2.mixed_full grid r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  EX (occupied_data_2: (@list Z))  (cell: Z) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < r) ”
  &&  “ (0 <= j) ”
  &&  “ (j < c) ”
  &&  “ (WallColumnsDuringRow grid_data i j occupied_data_2 ) ”
  &&  “ (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))) ”
  &&  “ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell))) ”
  &&  ((((grid + (i * (105 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> cell)
  **  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= i)) (PreH2 : (i < r)) (PreH3 : (0 <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data )) (PreH12 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH14 : (0 <= i)) (PreH15 : (i < r)) (PreH16 : (0 <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data )),
  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 (Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
|--
  “ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) ((Array2.mixed_val ((Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant)) (j))))) ”
  &&  “ ((Array2.mixed_val ((Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant)) (j)) = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))) ”
  &&  “ (Array2.mixed_def (Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant) j ) ”
  &&  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= i)) (PreH2 : (i < r)) (PreH3 : (0 <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data )) (PreH12 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH14 : (0 <= i)) (PreH15 : (i < r)) (PreH16 : (0 <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data )),
  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 (Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
|--
  “ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) ((Array2.mixed_val ((Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant)) (j))))) ”
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= i)) (PreH2 : (i < r)) (PreH3 : (0 <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data )) (PreH12 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH14 : (0 <= i)) (PreH15 : (i < r)) (PreH16 : (0 <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data )),
  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 (Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
|--
  “ ((Array2.mixed_val ((Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant)) (j)) = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))) ”
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= i)) (PreH2 : (i < r)) (PreH3 : (0 <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data )) (PreH12 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH14 : (0 <= i)) (PreH15 : (i < r)) (PreH16 : (0 <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data )),
  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 (Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
|--
  “ (Array2.mixed_def (Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant) j ) ”
.

Definition solver_entail_wit_3_split_goal_spatial :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= i)) (PreH2 : (i < r)) (PreH3 : (0 <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))))) (PreH6 : (j < c)) (PreH7 : (1 <= r)) (PreH8 : (r <= 100)) (PreH9 : (1 <= c)) (PreH10 : (c <= 100)) (PreH11 : (Pre r c grid_data )) (PreH12 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH14 : (0 <= i)) (PreH15 : (i < r)) (PreH16 : (0 <= j)) (PreH17 : (j <= c)) (PreH18 : (WallColumnsDuringRow grid_data i j occupied_data )),
  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 (Znth i (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) inhabitant) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
|--
  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
.

Definition solver_entail_wit_4_1 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  (IntArray.full ( &( "occupied" ) ) 100 ((@replace_Znth Z) (j) (1) (occupied_data)) )
  **  (CharArray2.mixed_full grid r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < r) ”
  &&  “ (0 <= j) ”
  &&  “ (j < c) ”
  &&  “ (WallColumnsDuringRow grid_data i (j + 1 ) occupied_data_2 ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  (CharArray2.mixed_full grid r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
|--
  “ (WallColumnsDuringRow grid_data i (j + 1 ) ((@replace_Znth Z) (j) (1) (occupied_data)) ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  (CharArray2.mixed_full grid r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
|--
  “ (WallColumnsDuringRow grid_data i (j + 1 ) ((@replace_Znth Z) (j) (1) (occupied_data)) ) ”
.

Definition solver_entail_wit_4_1_split_goal_spatial :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  (CharArray2.mixed_full grid r 105 (Array2.replace_mixed_row (i) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) (grid_mem)) )
|--
  (CharArray2.mixed_full grid r 105 grid_mem )
.

Definition solver_entail_wit_4_2 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell <> 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  ((((grid + (i * (105 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> cell)
  **  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < r) ”
  &&  “ (0 <= j) ”
  &&  “ (j < c) ”
  &&  “ (WallColumnsDuringRow grid_data i (j + 1 ) occupied_data_2 ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell <> 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  ((((grid + (i * (105 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> cell)
  **  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
|--
  “ (WallColumnsDuringRow grid_data i (j + 1 ) occupied_data ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell <> 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  ((((grid + (i * (105 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> cell)
  **  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
|--
  “ (WallColumnsDuringRow grid_data i (j + 1 ) occupied_data ) ”
.

Definition solver_entail_wit_4_2_split_goal_spatial :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell <> 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  ((((grid + (i * (105 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> cell)
  **  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
|--
  (CharArray2.mixed_full grid r 105 grid_mem )
.

Definition solver_entail_wit_5 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )),
  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= r) ”
  &&  “ (WallColumnsAfterRows grid_data (i + 1 ) occupied_data_2 ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )),
  TT && emp 
|--
  “ (WallColumnsAfterRows grid_data (i + 1 ) occupied_data ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )),
  (WallColumnsAfterRows grid_data (i + 1 ) occupied_data )
.

Definition solver_entail_wit_6 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (1 <= r)) (PreH2 : (r <= 100)) (PreH3 : (1 <= c)) (PreH4 : (c <= 100)) (PreH5 : (Pre r c grid_data )) (PreH6 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : (0 <= i)) (PreH9 : (i < r)) (PreH10 : (0 <= j)) (PreH11 : (j < c)) (PreH12 : (WallColumnsDuringRow grid_data i (j + 1 ) occupied_data )),
  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < r) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= c) ”
  &&  “ (WallColumnsDuringRow grid_data i (j + 1 ) occupied_data_2 ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
.

Definition solver_entail_wit_7 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= c) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (WallColumnsAfterRows grid_data r occupied_data_2 ) ”
  &&  “ (SegmentCountPrefix grid_data 0 0 ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data 0 0 ) ”
  &&  “ (WallColumnsAfterRows grid_data r occupied_data ) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  (SegmentCountPrefix grid_data 0 0 )
.

Definition solver_entail_wit_7_split_goal_2 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z)  (PreH1 : (i >= r)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i <= r)) (PreH11 : (WallColumnsAfterRows grid_data i occupied_data )),
  (WallColumnsAfterRows grid_data r occupied_data )
.

Definition solver_entail_wit_8_1 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) = 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= c) ”
  &&  “ (0 <= (segments + 1 )) ”
  &&  “ ((segments + 1 ) <= (j + 1 )) ”
  &&  “ (WallColumnsAfterRows grid_data r occupied_data_2 ) ”
  &&  “ (SegmentCountPrefix grid_data (j + 1 ) (segments + 1 ) ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) = 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data (j + 1 ) (segments + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_8_1_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) = 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (SegmentCountPrefix grid_data (j + 1 ) (segments + 1 ) )
.

Definition solver_entail_wit_8_2 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= c) ”
  &&  “ (0 <= (segments + 1 )) ”
  &&  “ ((segments + 1 ) <= (j + 1 )) ”
  &&  “ (WallColumnsAfterRows grid_data r occupied_data_2 ) ”
  &&  “ (SegmentCountPrefix grid_data (j + 1 ) (segments + 1 ) ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data (0 + 1 ) (segments + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_8_2_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  (SegmentCountPrefix grid_data (0 + 1 ) (segments + 1 ) )
.

Definition solver_entail_wit_8_3 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth j occupied_data 0) = 0)) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data )) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : (0 <= j)) (PreH11 : (j <= c)) (PreH12 : (0 <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH15 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= c) ”
  &&  “ (0 <= segments) ”
  &&  “ (segments <= (j + 1 )) ”
  &&  “ (WallColumnsAfterRows grid_data r occupied_data_2 ) ”
  &&  “ (SegmentCountPrefix grid_data (j + 1 ) segments ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth j occupied_data 0) = 0)) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data )) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : (0 <= j)) (PreH11 : (j <= c)) (PreH12 : (0 <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH15 : (SegmentCountPrefix grid_data j segments )),
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data (j + 1 ) segments ) ”
  &&  emp
).

Definition solver_entail_wit_8_3_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth j occupied_data 0) = 0)) (PreH2 : (j < c)) (PreH3 : (1 <= r)) (PreH4 : (r <= 100)) (PreH5 : (1 <= c)) (PreH6 : (c <= 100)) (PreH7 : (Pre r c grid_data )) (PreH8 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : (0 <= j)) (PreH11 : (j <= c)) (PreH12 : (0 <= segments)) (PreH13 : (segments <= j)) (PreH14 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH15 : (SegmentCountPrefix grid_data j segments )),
  (SegmentCountPrefix grid_data (j + 1 ) segments )
.

Definition solver_entail_wit_8_4 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) <> 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  EX (occupied_data_2: (@list Z)) ,
  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= c) ”
  &&  “ (0 <= segments) ”
  &&  “ (segments <= (j + 1 )) ”
  &&  “ (WallColumnsAfterRows grid_data r occupied_data_2 ) ”
  &&  “ (SegmentCountPrefix grid_data (j + 1 ) segments ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data_2 )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) <> 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  TT && emp 
|--
  “ (SegmentCountPrefix grid_data (j + 1 ) segments ) ”
  &&  emp
).

Definition solver_entail_wit_8_4_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : ((Znth (j - 1 ) occupied_data 0) <> 0)) (PreH2 : (j <> 0)) (PreH3 : ((Znth j occupied_data 0) <> 0)) (PreH4 : (j < c)) (PreH5 : (1 <= r)) (PreH6 : (r <= 100)) (PreH7 : (1 <= c)) (PreH8 : (c <= 100)) (PreH9 : (Pre r c grid_data )) (PreH10 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH12 : (0 <= j)) (PreH13 : (j <= c)) (PreH14 : (0 <= segments)) (PreH15 : (segments <= j)) (PreH16 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH17 : (SegmentCountPrefix grid_data j segments )),
  (SegmentCountPrefix grid_data (j + 1 ) segments )
.

Definition solver_return_wit_1 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= j)) (PreH10 : (j <= c)) (PreH11 : (0 <= segments)) (PreH12 : (segments <= j)) (PreH13 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH14 : (SegmentCountPrefix grid_data j segments )),
  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (Spec r c grid_data segments ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= j)) (PreH10 : (j <= c)) (PreH11 : (0 <= segments)) (PreH12 : (segments <= j)) (PreH13 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH14 : (SegmentCountPrefix grid_data j segments )),
  TT && emp 
|--
  “ (Spec r c grid_data segments ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j >= c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= j)) (PreH10 : (j <= c)) (PreH11 : (0 <= segments)) (PreH12 : (segments <= j)) (PreH13 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH14 : (SegmentCountPrefix grid_data j segments )),
  (Spec r c grid_data segments )
.

Definition solver_partial_solve_wit_1_pure :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )),
  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))) ”
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (r <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (c >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (j < c)) (PreH10 : (1 <= r)) (PreH11 : (r <= 100)) (PreH12 : (1 <= c)) (PreH13 : (c <= 100)) (PreH14 : (Pre r c grid_data )) (PreH15 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH16 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH17 : (0 <= i)) (PreH18 : (i < r)) (PreH19 : (0 <= j)) (PreH20 : (j <= c)) (PreH21 : (WallColumnsDuringRow grid_data i j occupied_data )),
  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))) ”
).

Definition solver_partial_solve_wit_1_pure_split_goal_1 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (r <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (c >= INT_MIN)) (PreH8 : (r >= INT_MIN)) (PreH9 : (j < c)) (PreH10 : (1 <= r)) (PreH11 : (r <= 100)) (PreH12 : (1 <= c)) (PreH13 : (c <= 100)) (PreH14 : (Pre r c grid_data )) (PreH15 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH16 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH17 : (0 <= i)) (PreH18 : (i < r)) (PreH19 : (0 <= j)) (PreH20 : (j <= c)) (PreH21 : (WallColumnsDuringRow grid_data i j occupied_data )),
  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))) ”
.

Definition solver_partial_solve_wit_1_aux :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j < c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )),
  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (0 <= i) ”
  &&  “ (i < r) ”
  &&  “ (0 <= j) ”
  &&  “ (j < c) ”
  &&  “ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))) ”
  &&  “ (j < c) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < r) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= c) ”
  &&  “ (WallColumnsDuringRow grid_data i j occupied_data ) ”
  &&  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
.

Definition solver_partial_solve_wit_1 := solver_partial_solve_wit_1_pure -> solver_partial_solve_wit_1_aux.

Definition solver_partial_solve_wit_2 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (cell: Z) (i: Z) (j: Z)  (PreH1 : (cell = 66)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= i)) (PreH10 : (i < r)) (PreH11 : (0 <= j)) (PreH12 : (j < c)) (PreH13 : (WallColumnsDuringRow grid_data i j occupied_data )) (PreH14 : (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))) (PreH15 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell)))),
  ((((grid + (i * (105 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> cell)
  **  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (cell = 66) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < r) ”
  &&  “ (0 <= j) ”
  &&  “ (j < c) ”
  &&  “ (WallColumnsDuringRow grid_data i j occupied_data ) ”
  &&  “ (cell = ((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))) ”
  &&  “ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (cell))) ”
  &&  (((( &( "occupied" ) ) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "occupied" ) ) j 0 100 occupied_data )
  **  ((((grid + (i * (105 * sizeof(CHAR)))) + (j * sizeof(CHAR)))) # Char  |-> cell)
  **  (CharArray.mixed_missing_i (grid + (i * (105 * sizeof(CHAR)))) j 0 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
.

Definition solver_partial_solve_wit_3 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j < c)) (PreH2 : (1 <= r)) (PreH3 : (r <= 100)) (PreH4 : (1 <= c)) (PreH5 : (c <= 100)) (PreH6 : (Pre r c grid_data )) (PreH7 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH8 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH9 : (0 <= j)) (PreH10 : (j <= c)) (PreH11 : (0 <= segments)) (PreH12 : (segments <= j)) (PreH13 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH14 : (SegmentCountPrefix grid_data j segments )),
  (CharArray2.mixed_full grid r 105 grid_mem )
  **  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
|--
  “ (j < c) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= c) ”
  &&  “ (0 <= segments) ”
  &&  “ (segments <= j) ”
  &&  “ (WallColumnsAfterRows grid_data r occupied_data ) ”
  &&  “ (SegmentCountPrefix grid_data j segments ) ”
  &&  (((( &( "occupied" ) ) + (j * sizeof(INT)))) # Int  |-> (Znth j occupied_data 0))
  **  (IntArray.missing_i ( &( "occupied" ) ) j 0 100 occupied_data )
  **  (CharArray2.mixed_full grid r 105 grid_mem )
.

Definition solver_partial_solve_wit_4 :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (occupied_data: (@list Z)) (j: Z) (segments: Z)  (PreH1 : (j <> 0)) (PreH2 : ((Znth j occupied_data 0) <> 0)) (PreH3 : (j < c)) (PreH4 : (1 <= r)) (PreH5 : (r <= 100)) (PreH6 : (1 <= c)) (PreH7 : (c <= 100)) (PreH8 : (Pre r c grid_data )) (PreH9 : (((@Zlength (@list (@option Z))) (grid_mem)) = r)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH11 : (0 <= j)) (PreH12 : (j <= c)) (PreH13 : (0 <= segments)) (PreH14 : (segments <= j)) (PreH15 : (WallColumnsAfterRows grid_data r occupied_data )) (PreH16 : (SegmentCountPrefix grid_data j segments )),
  (IntArray.full ( &( "occupied" ) ) 100 occupied_data )
  **  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (j <> 0) ”
  &&  “ ((Znth j occupied_data 0) <> 0) ”
  &&  “ (j < c) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= 100) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= 100) ”
  &&  “ (Pre r c grid_data ) ”
  &&  “ (((@Zlength (@list (@option Z))) (grid_mem)) = r) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < r)) -> (((((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z)))))) = 105) /\ forall (col : Z), (((0 <= col) /\ (col < c)) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (grid_data) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (c) (((@Znth (@list (@option Z))) (row) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= c) ”
  &&  “ (0 <= segments) ”
  &&  “ (segments <= j) ”
  &&  “ (WallColumnsAfterRows grid_data r occupied_data ) ”
  &&  “ (SegmentCountPrefix grid_data j segments ) ”
  &&  (((( &( "occupied" ) ) + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) occupied_data 0))
  **  (IntArray.missing_i ( &( "occupied" ) ) (j - 1 ) 0 100 occupied_data )
  **  (CharArray2.mixed_full grid r 105 grid_mem )
.

Definition solver_which_implies_wit_1 :=
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < r)) (PreH3 : (0 <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))))),
  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  “ (0 <= i) ”
  &&  “ (i < r) ”
  &&  “ (0 <= j) ”
  &&  “ (j < c) ”
  &&  “ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0))))) ”
  &&  (CharArray.mixed_full (grid + (i * (105 * sizeof(CHAR)))) 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
) \/
(
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < r)) (PreH3 : (0 <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))))),
  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  (CharArray.mixed_full (grid + (i * (105 * sizeof(CHAR)))) 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
).

Definition solver_which_implies_wit_1_split_goal_spatial :=
forall (grid_data: (@list (@list Z))) (grid_mem: (@list (@list (@option Z)))) (grid: Z) (r: Z) (c: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < r)) (PreH3 : (0 <= j)) (PreH4 : (j < c)) (PreH5 : (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (grid_data) ((@nil Z)))) (0)))))),
  (CharArray2.mixed_full grid r 105 grid_mem )
|--
  (CharArray.mixed_full (grid + (i * (105 * sizeof(CHAR)))) 105 ((@Znth (@list (@option Z))) (i) (grid_mem) ((@nil (@option Z)))) )
  **  (CharArray2.mixed_missing_i grid i 0 r 105 grid_mem )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Axiom proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Axiom proof_of_solver_entail_wit_8_3 : solver_entail_wit_8_3.
Axiom proof_of_solver_entail_wit_8_4 : solver_entail_wit_8_4.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1.

End VC_Correct.
