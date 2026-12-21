From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2022.P8865 Require Import plant_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2022.P8865 Require Import plant_c_program_spec.
Import plant_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2022.P8865.plant_lib.
Local Open Scope sac_scope.

(*----- Function plant_read -----*)

Definition plant_read_safety_wit_1 :=
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (0 <= row)) (PreH6 : (row < n)) (PreH7 : (0 <= col)) (PreH8 : (col < m)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray2.full table n m rows )
|--
  “ (((row * m ) + col ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((row * m ) + col )) ”
.

Definition plant_read_safety_wit_2 :=
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (0 <= row)) (PreH6 : (row < n)) (PreH7 : (0 <= col)) (PreH8 : (col < m)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  (IntArray2.full table n m rows )
|--
  “ ((row * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row * m )) ”
.

Definition plant_read_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (0 <= row)) (PreH6 : (row < n)) (PreH7 : (0 <= col)) (PreH8 : (col < m)),
  (((table + (((row * m ) + col ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (col) ((Znth row rows inhabitant)) (0)))
  **  (IntArray.missing_i (table + ((row * m ) * sizeof(INT))) col 0 m (Znth row rows inhabitant) )
  **  (IntArray2.missing_i table row 0 n m rows )
|--
  “ (((@Znth Z) (col) ((Znth row rows inhabitant)) (0)) = (Znth col (Znth row rows inhabitant) 0)) ”
  &&  (IntArray2.full table n m rows )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth row rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (col) ((Znth row rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= col)) (PreH10 : (col < m)),
  (((table + (((row * m ) + col ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (col) ((Znth row rows inhabitant)) (0)))
  **  (IntArray.missing_i (table + ((row * m ) * sizeof(INT))) col 0 m (Znth row rows inhabitant) )
  **  (IntArray2.missing_i table row 0 n m rows )
|--
  (IntArray2.full table n m rows )
).

Definition plant_read_return_wit_1_split_goal_spatial :=
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (col) ((Znth row rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (col) ((Znth row rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= col)) (PreH10 : (col < m)),
  (((table + (((row * m ) + col ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (col) ((Znth row rows inhabitant)) (0)))
  **  (IntArray.missing_i (table + ((row * m ) * sizeof(INT))) col 0 m (Znth row rows inhabitant) )
  **  (IntArray2.missing_i table row 0 n m rows )
|--
  (IntArray2.full table n m rows )
.

Definition plant_read_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (0 <= row)) (PreH6 : (row < n)) (PreH7 : (0 <= col)) (PreH8 : (col < m)),
  (IntArray2.full table n m rows )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < m) ”
  &&  (((table + (((row * m ) + col ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (col) ((Znth row rows inhabitant)) (0)))
  **  (IntArray.missing_i (table + ((row * m ) * sizeof(INT))) col 0 m (Znth row rows inhabitant) )
  **  (IntArray2.missing_i table row 0 n m rows )
.

(*----- Function plant_write -----*)

Definition plant_write_safety_wit_1 :=
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z) (value: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (0 <= row)) (PreH6 : (row < n)) (PreH7 : (0 <= col)) (PreH8 : (col < m)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray2.full table n m rows )
|--
  “ (((row * m ) + col ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((row * m ) + col )) ”
.

Definition plant_write_safety_wit_2 :=
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z) (value: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (0 <= row)) (PreH6 : (row < n)) (PreH7 : (0 <= col)) (PreH8 : (col < m)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "table" ) )) # Ptr  |-> table)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray2.full table n m rows )
|--
  “ ((row * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row * m )) ”
.

Definition plant_write_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (0 <= row)) (PreH6 : (row < n)) (PreH7 : (0 <= col)) (PreH8 : (col < m)),
  (((table + (((row * m ) + col ) * sizeof(INT)))) # Int  |-> value)
  **  (IntArray.missing_i (table + ((row * m ) * sizeof(INT))) col 0 m (Znth row rows inhabitant) )
  **  (IntArray2.missing_i table row 0 n m rows )
|--
  (IntArray2.full table n m ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (value) ((Znth row rows inhabitant)))) (rows)) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= col)) (PreH10 : (col < m)),
  (((table + (((row * m ) + col ) * sizeof(INT)))) # Int  |-> value)
  **  (IntArray.missing_i (table + ((row * m ) * sizeof(INT))) col 0 m (Znth row rows inhabitant) )
  **  (IntArray2.missing_i table row 0 n m rows )
|--
  (IntArray2.full table n m ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (value) ((Znth row rows inhabitant)))) (rows)) )
).

Definition plant_write_return_wit_1_split_goal_spatial :=
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z) (value: Z)  `(Inhabited (@list Z)) (PreH1 : (value <= INT_MAX)) (PreH2 : (value >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= col)) (PreH10 : (col < m)),
  (((table + (((row * m ) + col ) * sizeof(INT)))) # Int  |-> value)
  **  (IntArray.missing_i (table + ((row * m ) * sizeof(INT))) col 0 m (Znth row rows inhabitant) )
  **  (IntArray2.missing_i table row 0 n m rows )
|--
  (IntArray2.full table n m ((@replace_Znth (@list Z)) (row) (((@replace_Znth Z) (col) (value) ((Znth row rows inhabitant)))) (rows)) )
.

Definition plant_write_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (table: Z) (row: Z) (col: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (0 <= row)) (PreH6 : (row < n)) (PreH7 : (0 <= col)) (PreH8 : (col < m)),
  (IntArray2.full table n m rows )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= col) ”
  &&  “ (col < m) ”
  &&  (((table + (((row * m ) + col ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (table + ((row * m ) * sizeof(INT))) col 0 m (Znth row rows inhabitant) )
  **  (IntArray2.missing_i table row 0 n m rows )
.

(*----- Function count_patterns -----*)

Definition count_patterns_safety_wit_1 :=
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z)  `(Inhabited (@list Z)) (PreH1 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH2 : (((@Zlength (@list Z)) (r0)) = n)) (PreH3 : (((@Zlength (@list Z)) (d0)) = n)) (PreH4 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r0 )
  **  (IntArray2.full downward n m d0 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition count_patterns_safety_wit_2 :=
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z)  `(Inhabited (@list Z)) (PreH1 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH2 : (((@Zlength (@list Z)) (r0)) = n)) (PreH3 : (((@Zlength (@list Z)) (d0)) = n)) (PreH4 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r0 )
  **  (IntArray2.full downward n m d0 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_3 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : ((-1) <= i)) (PreH6 : (i < n)) (PreH7 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH8 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_4 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((m - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m - 1 )) ”
.

Definition count_patterns_safety_wit_5 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_6 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : ((-1) <= j)) (PreH8 : (j < m)) (PreH9 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH10 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_7 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_8 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_9 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((i * (m + 1 ) ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * (m + 1 ) ) + j )) ”
.

Definition count_patterns_safety_wit_10 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i * (m + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * (m + 1 ) )) ”
.

Definition count_patterns_safety_wit_11 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition count_patterns_safety_wit_12 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_13 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition count_patterns_safety_wit_14 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : (j >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((-1) <= j)) (PreH10 : (j < m)) (PreH11 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition count_patterns_safety_wit_15 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : (j >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((-1) <= j)) (PreH10 : (j < m)) (PreH11 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_16 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((i * (m + 1 ) ) + (j + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * (m + 1 ) ) + (j + 1 ) )) ”
.

Definition count_patterns_safety_wit_17 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition count_patterns_safety_wit_18 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i * (m + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * (m + 1 ) )) ”
.

Definition count_patterns_safety_wit_19 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition count_patterns_safety_wit_20 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_21 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_22 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition count_patterns_safety_wit_23 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
).

Definition count_patterns_safety_wit_23_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
.

Definition count_patterns_safety_wit_23_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition count_patterns_safety_wit_24 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition count_patterns_safety_wit_25 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_26 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_27 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_28 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) >= m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_29 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_30 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_31 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) >= m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_32 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_33 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((i + 1 ) * (m + 1 ) ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i + 1 ) * (m + 1 ) ) + j )) ”
.

Definition count_patterns_safety_wit_34 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((i + 1 ) * (m + 1 ) ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i + 1 ) * (m + 1 ) ) + j )) ”
.

Definition count_patterns_safety_wit_35 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((i + 1 ) * (m + 1 ) ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i + 1 ) * (m + 1 ) ) + j )) ”
.

Definition count_patterns_safety_wit_36 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((i + 1 ) * (m + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i + 1 ) * (m + 1 ) )) ”
.

Definition count_patterns_safety_wit_37 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((i + 1 ) * (m + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i + 1 ) * (m + 1 ) )) ”
.

Definition count_patterns_safety_wit_38 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((i + 1 ) * (m + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i + 1 ) * (m + 1 ) )) ”
.

Definition count_patterns_safety_wit_39 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition count_patterns_safety_wit_40 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition count_patterns_safety_wit_41 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition count_patterns_safety_wit_42 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_43 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_44 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_45 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_46 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_47 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_48 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_49 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_50 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_51 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition count_patterns_safety_wit_52 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition count_patterns_safety_wit_53 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition count_patterns_safety_wit_54 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_2 + 1 )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval_2 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval_2 + 1 )) ”
).

Definition count_patterns_safety_wit_54_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval_2 + 1 ) <= INT_MAX) ”
.

Definition count_patterns_safety_wit_54_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT_MIN) <= (retval_2 + 1 )) ”
.

Definition count_patterns_safety_wit_55 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_56 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_57 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_58 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
).

Definition count_patterns_safety_wit_58_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
.

Definition count_patterns_safety_wit_58_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition count_patterns_safety_wit_59 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_60 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_61 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_62 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
).

Definition count_patterns_safety_wit_62_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((retval + 1 ) <= INT_MAX) ”
.

Definition count_patterns_safety_wit_62_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition count_patterns_safety_wit_63 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_64 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_65 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_66 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition count_patterns_safety_wit_67 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_68 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval_2 + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_69 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval_2 + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_70 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_71 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_72 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_73 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_74 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_75 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_76 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_77 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_78 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_79 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_80 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_81 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_82 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_83 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_84 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_85 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_86 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : (j >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((-1) <= j)) (PreH10 : (j < m)) (PreH11 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition count_patterns_safety_wit_87 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : (j >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((-1) <= j)) (PreH10 : (j < m)) (PreH11 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_88 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  ((( &( "total_f" ) )) # Int64  |->_)
  **  ((( &( "total_c" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_89 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  ((( &( "total_c" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_90 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "total_f" ) )) # Int64  |-> 0)
  **  ((( &( "total_c" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_91 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (total_c: Z) (total_f: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j <= m)) (PreH8 : (0 <= total_c)) (PreH9 : (total_c < 998244353)) (PreH10 : (0 <= total_f)) (PreH11 : (total_f < 998244353)) (PreH12 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH13 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH15 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f )),
  ((( &( "upper" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_92 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (total_c: Z) (total_f: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j <= m)) (PreH8 : (0 <= total_c)) (PreH9 : (total_c < 998244353)) (PreH10 : (0 <= total_f)) (PreH11 : (total_f < 998244353)) (PreH12 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH13 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH15 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "upper" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_93 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((i * (m + 1 ) ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * (m + 1 ) ) + j )) ”
.

Definition count_patterns_safety_wit_94 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i * (m + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * (m + 1 ) )) ”
.

Definition count_patterns_safety_wit_95 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition count_patterns_safety_wit_96 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_97 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition count_patterns_safety_wit_98 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_patterns_safety_wit_99 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_patterns_safety_wit_100 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= 2)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH16 : (0 <= total_c)) (PreH17 : (total_c < 998244353)) (PreH18 : (0 <= total_f)) (PreH19 : (total_f < 998244353)) (PreH20 : (0 <= upper)) (PreH21 : (upper < 998244353)) (PreH22 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH23 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH26 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((i - 1 ) * (m + 1 ) ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * (m + 1 ) ) + j )) ”
.

Definition count_patterns_safety_wit_101 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= 2)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH16 : (0 <= total_c)) (PreH17 : (total_c < 998244353)) (PreH18 : (0 <= total_f)) (PreH19 : (total_f < 998244353)) (PreH20 : (0 <= upper)) (PreH21 : (upper < 998244353)) (PreH22 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH23 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH26 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((i - 1 ) * (m + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * (m + 1 ) )) ”
.

Definition count_patterns_safety_wit_102 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= 2)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH16 : (0 <= total_c)) (PreH17 : (total_c < 998244353)) (PreH18 : (0 <= total_f)) (PreH19 : (total_f < 998244353)) (PreH20 : (0 <= upper)) (PreH21 : (upper < 998244353)) (PreH22 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH23 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH26 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + 1 )) ”
.

Definition count_patterns_safety_wit_103 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= 2)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH16 : (0 <= total_c)) (PreH17 : (total_c < 998244353)) (PreH18 : (0 <= total_f)) (PreH19 : (total_f < 998244353)) (PreH20 : (0 <= upper)) (PreH21 : (upper < 998244353)) (PreH22 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH23 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH26 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition count_patterns_safety_wit_104 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= 2)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH16 : (0 <= total_c)) (PreH17 : (total_c < 998244353)) (PreH18 : (0 <= total_f)) (PreH19 : (total_f < 998244353)) (PreH20 : (0 <= upper)) (PreH21 : (upper < 998244353)) (PreH22 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH23 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH26 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_105 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= 2)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH16 : (0 <= total_c)) (PreH17 : (total_c < 998244353)) (PreH18 : (0 <= total_f)) (PreH19 : (total_f < 998244353)) (PreH20 : (0 <= upper)) (PreH21 : (upper < 998244353)) (PreH22 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH23 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH26 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_106 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= 2)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH16 : (0 <= total_c)) (PreH17 : (total_c < 998244353)) (PreH18 : (0 <= total_f)) (PreH19 : (total_f < 998244353)) (PreH20 : (0 <= upper)) (PreH21 : (upper < 998244353)) (PreH22 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH23 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH26 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition count_patterns_safety_wit_107 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((upper + retval ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_108 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((upper + retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (upper + retval )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((upper + retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (upper + retval )) ”
).

Definition count_patterns_safety_wit_108_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((upper + retval ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_108_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (upper + retval )) ”
.

Definition count_patterns_safety_wit_109 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : (i >= 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 2 )) ”
.

Definition count_patterns_safety_wit_110 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : (i >= 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_patterns_safety_wit_111 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_112 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_113 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((upper + retval ) % ( 998244353 ) ) * retval_2 )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((upper + retval ) % ( 998244353 ) ) * retval_2 )) ”
).

Definition count_patterns_safety_wit_113_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_113_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (((upper + retval ) % ( 998244353 ) ) * retval_2 )) ”
.

Definition count_patterns_safety_wit_114 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_115 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((upper * retval ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_116 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((upper * retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (upper * retval )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((upper * retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (upper * retval )) ”
).

Definition count_patterns_safety_wit_116_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((upper * retval ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_116_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (upper * retval )) ”
.

Definition count_patterns_safety_wit_117 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_118 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((upper * retval ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_119 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((upper * retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (upper * retval )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((upper * retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (upper * retval )) ”
).

Definition count_patterns_safety_wit_119_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((upper * retval ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_119_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (upper * retval )) ”
.

Definition count_patterns_safety_wit_120 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |->_)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_121 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_122 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) )) ”
).

Definition count_patterns_safety_wit_122_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_122_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) )) ”
.

Definition count_patterns_safety_wit_123 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_124 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((total_c + ((upper * retval ) % ( 998244353 ) ) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_125 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_c + ((upper * retval ) % ( 998244353 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_c + ((upper * retval ) % ( 998244353 ) ) )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_c + ((upper * retval ) % ( 998244353 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_c + ((upper * retval ) % ( 998244353 ) ) )) ”
).

Definition count_patterns_safety_wit_125_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_c + ((upper * retval ) % ( 998244353 ) ) ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_125_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (total_c + ((upper * retval ) % ( 998244353 ) ) )) ”
.

Definition count_patterns_safety_wit_126 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_127 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((total_c + ((upper * retval ) % ( 998244353 ) ) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_128 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_c + ((upper * retval ) % ( 998244353 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_c + ((upper * retval ) % ( 998244353 ) ) )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_c + ((upper * retval ) % ( 998244353 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_c + ((upper * retval ) % ( 998244353 ) ) )) ”
).

Definition count_patterns_safety_wit_128_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_c + ((upper * retval ) % ( 998244353 ) ) ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_128_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (total_c + ((upper * retval ) % ( 998244353 ) ) )) ”
.

Definition count_patterns_safety_wit_129 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_130 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_131 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) )) ”
).

Definition count_patterns_safety_wit_131_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_131_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) )) ”
.

Definition count_patterns_safety_wit_132 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 )) ”
).

Definition count_patterns_safety_wit_132_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_132_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 )) ”
.

Definition count_patterns_safety_wit_133 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_134 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_135 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) )) ”
).

Definition count_patterns_safety_wit_135_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_135_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) )) ”
.

Definition count_patterns_safety_wit_136 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((upper * retval ) % ( 998244353 ) ) * retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((upper * retval ) % ( 998244353 ) ) * retval_2 )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((upper * retval ) % ( 998244353 ) ) * retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((upper * retval ) % ( 998244353 ) ) * retval_2 )) ”
).

Definition count_patterns_safety_wit_136_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((upper * retval ) % ( 998244353 ) ) * retval_2 ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_136_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (((upper * retval ) % ( 998244353 ) ) * retval_2 )) ”
.

Definition count_patterns_safety_wit_137 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_138 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) <> (INT64_MIN)) \/ (998244353 <> (-1))) ”
  &&  “ (998244353 <> 0) ”
.

Definition count_patterns_safety_wit_139 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) )) ”
).

Definition count_patterns_safety_wit_139_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_139_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) )) ”
.

Definition count_patterns_safety_wit_140 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((upper * retval ) % ( 998244353 ) ) * retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((upper * retval ) % ( 998244353 ) ) * retval_2 )) ”
) \/
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((upper * retval ) % ( 998244353 ) ) * retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((upper * retval ) % ( 998244353 ) ) * retval_2 )) ”
).

Definition count_patterns_safety_wit_140_split_goal_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((((upper * retval ) % ( 998244353 ) ) * retval_2 ) <= INT64_MAX) ”
.

Definition count_patterns_safety_wit_140_split_goal_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((INT64_MIN) <= (((upper * retval ) % ( 998244353 ) ) * retval_2 )) ”
.

Definition count_patterns_safety_wit_141 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  ((( &( "pairs" ) )) # Int64  |-> ((upper * retval ) % ( 998244353 ) ))
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (998244353 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 998244353) ”
.

Definition count_patterns_safety_wit_142 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) ))
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_143 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) ))
  **  ((( &( "upper" ) )) # Int64  |-> ((upper + retval ) % ( 998244353 ) ))
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_144 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ))
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_145 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ))
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_146 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ))
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_147 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
  **  ((( &( "total_f" ) )) # Int64  |-> ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ))
  **  ((( &( "upper" ) )) # Int64  |-> upper)
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_148 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> 0)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_patterns_safety_wit_149 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  ((( &( "upper" ) )) # Int64  |-> 0)
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_safety_wit_150 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition count_patterns_safety_wit_151 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total_c" ) )) # Int64  |-> total_c)
  **  ((( &( "total_f" ) )) # Int64  |-> total_f)
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_patterns_entail_wit_1 :=
(
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z)  `(Inhabited (@list Z)) (PreH1 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH2 : (((@Zlength (@list Z)) (r0)) = n)) (PreH3 : (((@Zlength (@list Z)) (d0)) = n)) (PreH4 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r0 )
  **  (IntArray2.full downward n m d0 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r: (@list (@list Z)))  (d: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (n - 1 ) (m - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (n: Z) (m: Z)  `(Inhabited (@list Z)) (PreH1 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH2 : (((@Zlength (@list Z)) (r0)) = n)) (PreH3 : (((@Zlength (@list Z)) (d0)) = n)) (PreH4 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r0 d0 n m (n - 1 ) (m - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_1_split_goal_1 :=
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (n: Z) (m: Z)  `(Inhabited (@list Z)) (PreH1 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH2 : (((@Zlength (@list Z)) (r0)) = n)) (PreH3 : (((@Zlength (@list Z)) (d0)) = n)) (PreH4 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) r0 d0 n m (n - 1 ) (m - 1 ) )
.

Definition count_patterns_entail_wit_2 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (m - 1 )) ”
  &&  “ ((m - 1 ) < m) ”
  &&  “ ((0 <= (m - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (m - 1 ) )) /\ (((i * (m + 1 ) ) + (m - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (m - 1 )) /\ (((m - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((m - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((m - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (m - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (m - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (m - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (m - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  TT && emp 
|--
  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (((0 <= (m - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (m - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (m - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ ((0 <= (m - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (m - 1 ) )) /\ (((i * (m + 1 ) ) + (m - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  emp
).

Definition count_patterns_entail_wit_2_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))
.

Definition count_patterns_entail_wit_2_split_goal_2 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  (((0 <= (m - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (m - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (m - 1 ) ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_2_split_goal_3 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  ((0 <= (m - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (m - 1 ) )) /\ (((i * (m + 1 ) ) + (m - 1 ) ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_3 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m (i - 1 ) (m - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (i - 1 ) (m - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_3_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  (PreH1 : (j < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (i - 1 ) (m - 1 ) )
.

Definition count_patterns_entail_wit_4_1 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval_2 + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval_2 + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_1_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval_2 + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_4_2 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_2_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_4_3 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_3_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)))) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_4_4 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_4_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_4_5 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_5_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_4_6 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_6_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) >= n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_4_7 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_7_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_4_8 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_8_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_4_9 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_9_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_4_10 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : (j >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((-1) <= j)) (PreH10 : (j < m)) (PreH11 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= (j - 1 )) ”
  &&  “ ((j - 1 ) < m) ”
  &&  “ ((0 <= (j - 1 )) -> ((0 <= ((i * (m + 1 ) ) + (j - 1 ) )) /\ (((i * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ (((j - 1 ) + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + ((j - 1 ) + 1 ) )) /\ (((i * (m + 1 ) ) + ((j - 1 ) + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= (j - 1 )) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + (j - 1 ) )) /\ ((((i + 1 ) * (m + 1 ) ) + (j - 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m i (j - 1 ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : (j >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((-1) <= j)) (PreH10 : (j < m)) (PreH11 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  TT && emp 
|--
  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_4_10_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : (j >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : ((-1) <= j)) (PreH10 : (j < m)) (PreH11 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) n m i (j - 1 ) )
.

Definition count_patterns_entail_wit_5 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 998244353) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 998244353) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m 0 0 0 0 ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  TT && emp 
|--
  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m 0 0 0 0 ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  emp
).

Definition count_patterns_entail_wit_5_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m 0 0 0 0 )
.

Definition count_patterns_entail_wit_5_split_goal_2 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z)  (PreH1 : (i < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH9 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH10 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i (m - 1 ) )),
  (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )
.

Definition count_patterns_entail_wit_6 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (total_c: Z) (total_f: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j <= m)) (PreH8 : (0 <= total_c)) (PreH9 : (total_c < 998244353)) (PreH10 : (0 <= total_f)) (PreH11 : (total_f < 998244353)) (PreH12 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH13 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH15 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((0 < n) -> ((0 <= ((0 * (m + 1 ) ) + j )) /\ (((0 * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= 0) -> ((0 <= (((0 - 1 ) * (m + 1 ) ) + j )) /\ ((((0 - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((0 < n) -> (((0 + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= 0) -> ((0 <= ((0 - 1 ) * (m + 1 ) )) /\ ((0 * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 998244353) ”
  &&  “ (0 = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((0 - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (total_c: Z) (total_f: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j <= m)) (PreH8 : (0 <= total_c)) (PreH9 : (total_c < 998244353)) (PreH10 : (0 <= total_f)) (PreH11 : (total_f < 998244353)) (PreH12 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH13 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH15 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f )),
  TT && emp 
|--
  “ (0 = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((0 - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ ((0 < n) -> (((0 + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  emp
).

Definition count_patterns_entail_wit_6_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (total_c: Z) (total_f: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j <= m)) (PreH8 : (0 <= total_c)) (PreH9 : (total_c < 998244353)) (PreH10 : (0 <= total_f)) (PreH11 : (total_f < 998244353)) (PreH12 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH13 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH15 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f )),
  (0 = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((0 - 1 )) (j)) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_6_split_goal_2 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (total_c: Z) (total_f: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j <= m)) (PreH8 : (0 <= total_c)) (PreH9 : (total_c < 998244353)) (PreH10 : (0 <= total_f)) (PreH11 : (total_f < 998244353)) (PreH12 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH13 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH15 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f )),
  ((0 < n) -> (((0 + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))
.

Definition count_patterns_entail_wit_7_1 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= (((i + 1 ) - 1 ) * (m + 1 ) )) /\ (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) )) ”
  &&  “ (((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) )) ”
  &&  “ (((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((upper + retval ) % ( 998244353 ) )) ”
  &&  “ (((upper + retval ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (((upper + retval ) % ( 998244353 ) ) = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ) ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  TT && emp 
|--
  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ) ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) ) ) ”
  &&  “ (((upper + retval ) % ( 998244353 ) ) = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (((upper + retval ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((upper + retval ) % ( 998244353 ) )) ”
  &&  “ (((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) )) ”
  &&  “ (((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) )) ”
  &&  “ (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  emp
).

Definition count_patterns_entail_wit_7_1_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ) ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) ) )
.

Definition count_patterns_entail_wit_7_1_split_goal_2 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((upper + retval ) % ( 998244353 ) ) = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_1_split_goal_3 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((upper + retval ) % ( 998244353 ) ) < 998244353)
.

Definition count_patterns_entail_wit_7_1_split_goal_4 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (0 <= ((upper + retval ) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_1_split_goal_5 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) ) < 998244353)
.

Definition count_patterns_entail_wit_7_1_split_goal_6 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (0 <= ((total_f + (((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) * retval_3 ) ) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_1_split_goal_7 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ) < 998244353)
.

Definition count_patterns_entail_wit_7_1_split_goal_8 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (0 <= ((total_c + ((((upper + retval ) % ( 998244353 ) ) * retval_2 ) % ( 998244353 ) ) ) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_1_split_goal_9 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))
.

Definition count_patterns_entail_wit_7_1_split_goal_10 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_7_1_split_goal_11 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_3 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH4 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (i >= 2)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH20 : (0 <= total_c)) (PreH21 : (total_c < 998244353)) (PreH22 : (0 <= total_f)) (PreH23 : (total_f < 998244353)) (PreH24 : (0 <= upper)) (PreH25 : (upper < 998244353)) (PreH26 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH27 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH29 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH30 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_7_2 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= (((i + 1 ) - 1 ) * (m + 1 ) )) /\ (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) )) ”
  &&  “ (((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) )) ”
  &&  “ (((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  TT && emp 
|--
  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) ) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) )) ”
  &&  “ (((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) )) ”
  &&  “ (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  emp
).

Definition count_patterns_entail_wit_7_2_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) )
.

Definition count_patterns_entail_wit_7_2_split_goal_2 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_2_split_goal_3 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) < 998244353)
.

Definition count_patterns_entail_wit_7_2_split_goal_4 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (0 <= ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_2_split_goal_5 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) < 998244353)
.

Definition count_patterns_entail_wit_7_2_split_goal_6 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (0 <= ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_2_split_goal_7 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))
.

Definition count_patterns_entail_wit_7_2_split_goal_8 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_7_2_split_goal_9 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : (i < 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_7_3 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= (((i + 1 ) - 1 ) * (m + 1 ) )) /\ (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) )) ”
  &&  “ (((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) )) ”
  &&  “ (((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  TT && emp 
|--
  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) ) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) )) ”
  &&  “ (((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) < 998244353) ”
  &&  “ (0 <= ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) )) ”
  &&  “ (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  emp
).

Definition count_patterns_entail_wit_7_3_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) )
.

Definition count_patterns_entail_wit_7_3_split_goal_2 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_3_split_goal_3 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ) < 998244353)
.

Definition count_patterns_entail_wit_7_3_split_goal_4 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (0 <= ((total_f + (((upper * retval ) % ( 998244353 ) ) * retval_2 ) ) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_3_split_goal_5 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ) < 998244353)
.

Definition count_patterns_entail_wit_7_3_split_goal_6 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (0 <= ((total_c + ((upper * retval ) % ( 998244353 ) ) ) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_3_split_goal_7 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))
.

Definition count_patterns_entail_wit_7_3_split_goal_8 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_7_3_split_goal_9 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i d inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_7_4 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= (((i + 1 ) - 1 ) * (m + 1 ) )) /\ (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 998244353) ”
  &&  “ (0 = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) total_c total_f ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  TT && emp 
|--
  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) total_c total_f ) ”
  &&  “ (0 = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  emp
).

Definition count_patterns_entail_wit_7_4_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j (i + 1 ) total_c total_f )
.

Definition count_patterns_entail_wit_7_4_split_goal_2 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (0 = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) (((i + 1 ) - 1 )) (j)) % ( 998244353 ) ))
.

Definition count_patterns_entail_wit_7_4_split_goal_3 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((i + 1 ) < n) -> ((((i + 1 ) + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))
.

Definition count_patterns_entail_wit_7_4_split_goal_4 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  ((2 <= (i + 1 )) -> ((0 <= ((((i + 1 ) - 1 ) * (m + 1 ) ) + j )) /\ (((((i + 1 ) - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_7_4_split_goal_5 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 49)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH15 : (0 <= total_c)) (PreH16 : (total_c < 998244353)) (PreH17 : (0 <= total_f)) (PreH18 : (total_f < 998244353)) (PreH19 : (0 <= upper)) (PreH20 : (upper < 998244353)) (PreH21 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH22 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH25 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))
.

Definition count_patterns_entail_wit_8 :=
(
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r_2 d_2 n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m (j + 1 ) 0 total_c total_f ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  TT && emp 
|--
  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m (j + 1 ) 0 total_c total_f ) ”
  &&  emp
).

Definition count_patterns_entail_wit_8_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m (j + 1 ) 0 total_c total_f )
.

Definition count_patterns_return_wit_1 :=
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (total_c: Z) (total_f: Z)  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j <= m)) (PreH8 : (0 <= total_c)) (PreH9 : (total_c < 998244353)) (PreH10 : (0 <= total_f)) (PreH11 : (total_f < 998244353)) (PreH12 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH13 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH15 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> total_c)
  **  ((count_f) # Int64  |-> total_f)
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z)))  (cc: Z)  (ff: Z) ,
  “ (0 <= cc) ”
  &&  “ (cc < 998244353) ”
  &&  “ (0 <= ff) ”
  &&  “ (ff < 998244353) ”
  &&  “ (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m 1 1 cc ff ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> cc)
  **  ((count_f) # Int64  |-> ff)
) \/
(
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (total_c: Z) (total_f: Z)  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j <= m)) (PreH8 : (0 <= total_c)) (PreH9 : (total_c < 998244353)) (PreH10 : (0 <= total_f)) (PreH11 : (total_f < 998244353)) (PreH12 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH13 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH15 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f )),
  TT && emp 
|--
  “ (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m 1 1 total_c total_f ) ”
  &&  emp
).

Definition count_patterns_return_wit_1_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (m: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (total_c: Z) (total_f: Z)  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j <= m)) (PreH8 : (0 <= total_c)) (PreH9 : (total_c < 998244353)) (PreH10 : (0 <= total_f)) (PreH11 : (total_f < 998244353)) (PreH12 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH13 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH14 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH15 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j 0 total_c total_f )),
  (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m 1 1 total_c total_f )
.

Definition count_patterns_partial_solve_wit_1 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_2 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_3 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : ((-1) <= j)) (PreH9 : (j < m)) (PreH10 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH12 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH14 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH15 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH16 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (((garden + (((i * (m + 1 ) ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth ((i * (m + 1 ) ) + j ) bytes 0))
  **  (CharArray.missing_i garden ((i * (m + 1 ) ) + j ) 0 (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_4 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (j >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : ((-1) <= j)) (PreH11 : (j < m)) (PreH12 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH17 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (((garden + (((i * (m + 1 ) ) + (j + 1 ) ) * sizeof(CHAR)))) # Char  |-> (Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0))
  **  (CharArray.missing_i garden ((i * (m + 1 ) ) + (j + 1 ) ) 0 (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_5 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_6 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0)) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_7 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH3 : ((j + 1 ) < m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) < n) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (((garden + ((((i + 1 ) * (m + 1 ) ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0))
  **  (CharArray.missing_i garden (((i + 1 ) * (m + 1 ) ) + j ) 0 (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_8 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : ((j + 1 ) >= m)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (j >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((-1) <= j)) (PreH12 : (j < m)) (PreH13 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH18 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) < n) ”
  &&  “ ((j + 1 ) >= m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (((garden + ((((i + 1 ) * (m + 1 ) ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0))
  **  (CharArray.missing_i garden (((i + 1 ) * (m + 1 ) ) + j ) 0 (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_9 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + 1 ) < n)) (PreH2 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ ((i + 1 ) < n) ”
  &&  “ (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0)) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (((garden + ((((i + 1 ) * (m + 1 ) ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0))
  **  (CharArray.missing_i garden (((i + 1 ) * (m + 1 ) ) + j ) 0 (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_10 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0)) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_11 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH5 : (j >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((-1) <= j)) (PreH13 : (j < m)) (PreH14 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH19 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((j + 1 ) >= m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_12 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_13 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0))) (PreH5 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48)) (PreH6 : ((j + 1 ) < m)) (PreH7 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH8 : (j >= 0)) (PreH9 : (1 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 1000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : ((-1) <= j)) (PreH16 : (j < m)) (PreH17 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH19 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH20 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (retval_2 = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0)) ”
  &&  “ ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (retval = (Znth (j + 1 ) (Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant) 0)) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) = 48) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((retval + 1 )) ((Znth i ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) inhabitant)))) (((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)))) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_14 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH6 : (j >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : ((-1) <= j)) (PreH14 : (j < m)) (PreH15 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH18 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH19 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH20 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0)) ”
  &&  “ ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((j + 1 ) >= m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_15 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (i: Z) (j: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0))) (PreH2 : ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH7 : (j >= 0)) (PreH8 : (1 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 1000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : ((-1) <= j)) (PreH15 : (j < m)) (PreH16 : ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) ))))) (PreH18 : (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH19 : (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH20 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH21 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j )),
  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (retval = (Znth j (Znth (i + 1 ) ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) inhabitant) 0)) ”
  &&  “ ((Znth (((i + 1 ) * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + (j + 1 ) ) bytes 0) <> 48) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (j >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((-1) <= j) ”
  &&  “ (j < m) ”
  &&  “ ((0 <= j) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((j + 1 ) < m)) -> ((0 <= ((i * (m + 1 ) ) + (j + 1 ) )) /\ (((i * (m + 1 ) ) + (j + 1 ) ) < (n * (m + 1 ) )))) ”
  &&  “ (((0 <= j) /\ ((i + 1 ) < n)) -> ((0 <= (((i + 1 ) * (m + 1 ) ) + j )) /\ ((((i + 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ (((i + 1 ) < n) -> (((i + 2 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m i j ) ”
  &&  (IntArray2.full downward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i d inhabitant)))) (d)) )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (0) ((Znth i r inhabitant)))) (r)) )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_16 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (0 <= j)) (PreH7 : (j < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH11 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH12 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH13 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH14 : (0 <= total_c)) (PreH15 : (total_c < 998244353)) (PreH16 : (0 <= total_f)) (PreH17 : (total_f < 998244353)) (PreH18 : (0 <= upper)) (PreH19 : (upper < 998244353)) (PreH20 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH21 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH22 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH23 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH24 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f ) ”
  &&  (((garden + (((i * (m + 1 ) ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth ((i * (m + 1 ) ) + j ) bytes 0))
  **  (CharArray.missing_i garden ((i * (m + 1 ) ) + j ) 0 (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_17 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i >= 2)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH16 : (0 <= total_c)) (PreH17 : (total_c < 998244353)) (PreH18 : (0 <= total_f)) (PreH19 : (total_f < 998244353)) (PreH20 : (0 <= upper)) (PreH21 : (upper < 998244353)) (PreH22 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH23 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH26 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (i >= 2) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f ) ”
  &&  (((garden + ((((i - 1 ) * (m + 1 ) ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0))
  **  (CharArray.missing_i garden (((i - 1 ) * (m + 1 ) ) + j ) 0 (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_18 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH2 : (i >= 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= (i - 2 )) ”
  &&  “ ((i - 2 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (i >= 2) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f ) ”
  &&  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_19 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0)) ”
  &&  “ ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (i >= 2) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f ) ”
  &&  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_20 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : (i < 2)) (PreH2 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH13 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH15 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH16 : (0 <= total_c)) (PreH17 : (total_c < 998244353)) (PreH18 : (0 <= total_f)) (PreH19 : (total_f < 998244353)) (PreH20 : (0 <= upper)) (PreH21 : (upper < 998244353)) (PreH22 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH23 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH24 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH26 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (i < 2) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f ) ”
  &&  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_21 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z)  (PreH1 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH2 : (i >= 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48) ”
  &&  “ (i >= 2) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f ) ”
  &&  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_22 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z) (retval_2: Z)  `(Inhabited (@list Z)) (PreH1 : (retval_2 = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0))) (PreH3 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48)) (PreH4 : (i >= 2)) (PreH5 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 1000)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH17 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH18 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH19 : (0 <= total_c)) (PreH20 : (total_c < 998244353)) (PreH21 : (0 <= total_f)) (PreH22 : (total_f < 998244353)) (PreH23 : (0 <= upper)) (PreH24 : (upper < 998244353)) (PreH25 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH26 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH28 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH29 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (retval_2 = (Znth j (Znth i r inhabitant) 0)) ”
  &&  “ (retval = (Znth j (Znth (i - 2 ) r inhabitant) 0)) ”
  &&  “ ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) = 48) ”
  &&  “ (i >= 2) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f ) ”
  &&  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_23 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : (i < 2)) (PreH3 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH14 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH16 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH17 : (0 <= total_c)) (PreH18 : (total_c < 998244353)) (PreH19 : (0 <= total_f)) (PreH20 : (total_f < 998244353)) (PreH21 : (0 <= upper)) (PreH22 : (upper < 998244353)) (PreH23 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH24 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH25 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH27 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (retval = (Znth j (Znth i r inhabitant) 0)) ”
  &&  “ (i < 2) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f ) ”
  &&  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Definition count_patterns_partial_solve_wit_24 :=
forall (bytes: (@list Z)) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (j: Z) (i: Z) (total_c: Z) (total_f: Z) (upper: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Znth j (Znth i r inhabitant) 0))) (PreH2 : ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48)) (PreH3 : (i >= 2)) (PreH4 : ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 1000)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH15 : ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) ))))) (PreH16 : ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) )))) (PreH17 : ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) ))))) (PreH18 : (0 <= total_c)) (PreH19 : (total_c < 998244353)) (PreH20 : (0 <= total_f)) (PreH21 : (total_f < 998244353)) (PreH22 : (0 <= upper)) (PreH23 : (upper < 998244353)) (PreH24 : (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) ))) (PreH25 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )) (PreH26 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH27 : (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) )) (PreH28 : (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f )),
  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (retval = (Znth j (Znth i r inhabitant) 0)) ”
  &&  “ ((Znth (((i - 1 ) * (m + 1 ) ) + j ) bytes 0) <> 48) ”
  &&  “ (i >= 2) ”
  &&  “ ((Znth ((i * (m + 1 ) ) + j ) bytes 0) <> 49) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i < n) -> ((0 <= ((i * (m + 1 ) ) + j )) /\ (((i * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((2 <= i) -> ((0 <= (((i - 1 ) * (m + 1 ) ) + j )) /\ ((((i - 1 ) * (m + 1 ) ) + j ) < (n * (m + 1 ) )))) ”
  &&  “ ((i < n) -> (((i + 1 ) * (m + 1 ) ) <= (n * (m + 1 ) ))) ”
  &&  “ ((2 <= i) -> ((0 <= ((i - 1 ) * (m + 1 ) )) /\ ((i * (m + 1 ) ) <= (n * (m + 1 ) )))) ”
  &&  “ (0 <= total_c) ”
  &&  “ (total_c < 998244353) ”
  &&  “ (0 <= total_f) ”
  &&  “ (total_f < 998244353) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < 998244353) ”
  &&  “ (upper = ((PlantUpper ((PlantGardenRows (bytes) (n) (m))) (m) ((i - 1 )) (j)) % ( 998244353 ) )) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantRuns (PlantGardenRows (bytes) (n) (m)) r d n m (-1) (m - 1 ) ) ”
  &&  “ (PlantPrefix (PlantGardenRows (bytes) (n) (m)) n m j i total_c total_f ) ”
  &&  (IntArray2.full downward n m d )
  **  (IntArray2.full rightward n m r )
  **  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

(*----- Function plant_solve -----*)

Definition plant_solve_safety_wit_1 :=
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (n: Z) (m: Z) (c_scale: Z) (f_scale: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (cc: Z) (ff: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= cc)) (PreH2 : (cc < 998244353)) (PreH3 : (0 <= ff)) (PreH4 : (ff < 998244353)) (PreH5 : (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m 1 1 cc ff )) (PreH6 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH7 : (((@Zlength (@list Z)) (r0)) = n)) (PreH8 : (((@Zlength (@list Z)) (d0)) = n)) (PreH9 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000)) (PreH14 : (0 <= c_scale)) (PreH15 : (c_scale <= 1)) (PreH16 : (0 <= f_scale)) (PreH17 : (f_scale <= 1)) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> cc)
  **  ((count_f) # Int64  |-> ff)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "c_scale" ) )) # Int  |-> c_scale)
  **  ((( &( "f_scale" ) )) # Int  |-> f_scale)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
|--
  “ ((c_scale * cc ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (c_scale * cc )) ”
.

Definition plant_solve_safety_wit_2 :=
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (n: Z) (m: Z) (c_scale: Z) (f_scale: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (cc: Z) (ff: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= cc)) (PreH2 : (cc < 998244353)) (PreH3 : (0 <= ff)) (PreH4 : (ff < 998244353)) (PreH5 : (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m 1 1 cc ff )) (PreH6 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH7 : (((@Zlength (@list Z)) (r0)) = n)) (PreH8 : (((@Zlength (@list Z)) (d0)) = n)) (PreH9 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000)) (PreH14 : (0 <= c_scale)) (PreH15 : (c_scale <= 1)) (PreH16 : (0 <= f_scale)) (PreH17 : (f_scale <= 1)) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> (c_scale * cc ))
  **  ((count_f) # Int64  |-> ff)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "c_scale" ) )) # Int  |-> c_scale)
  **  ((( &( "f_scale" ) )) # Int  |-> f_scale)
  **  ((( &( "garden" ) )) # Ptr  |-> garden)
  **  ((( &( "rightward" ) )) # Ptr  |-> rightward)
  **  ((( &( "downward" ) )) # Ptr  |-> downward)
  **  ((( &( "count_c" ) )) # Ptr  |-> count_c)
  **  ((( &( "count_f" ) )) # Ptr  |-> count_f)
|--
  “ ((f_scale * ff ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (f_scale * ff )) ”
.

Definition plant_solve_return_wit_1 :=
(
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (n: Z) (m: Z) (c_scale: Z) (f_scale: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z) (r: (@list (@list Z))) (d: (@list (@list Z))) (cc: Z) (ff: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= cc)) (PreH2 : (cc < 998244353)) (PreH3 : (0 <= ff)) (PreH4 : (ff < 998244353)) (PreH5 : (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m 1 1 cc ff )) (PreH6 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH7 : (((@Zlength (@list Z)) (r0)) = n)) (PreH8 : (((@Zlength (@list Z)) (d0)) = n)) (PreH9 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000)) (PreH14 : (0 <= c_scale)) (PreH15 : (c_scale <= 1)) (PreH16 : (0 <= f_scale)) (PreH17 : (f_scale <= 1)) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r )
  **  (IntArray2.full downward n m d )
  **  ((count_c) # Int64  |-> (c_scale * cc ))
  **  ((count_f) # Int64  |-> (f_scale * ff ))
|--
  EX (r_2: (@list (@list Z)))  (d_2: (@list (@list Z)))  (cc_2: Z)  (ff_2: Z) ,
  “ (0 <= cc_2) ”
  &&  “ (cc_2 < 998244353) ”
  &&  “ (0 <= ff_2) ”
  &&  “ (ff_2 < 998244353) ”
  &&  “ (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m c_scale f_scale cc_2 ff_2 ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r_2 )
  **  (IntArray2.full downward n m d_2 )
  **  ((count_c) # Int64  |-> cc_2)
  **  ((count_f) # Int64  |-> ff_2)
) \/
(
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (n: Z) (m: Z) (c_scale: Z) (f_scale: Z) (cc: Z) (ff: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= cc)) (PreH2 : (cc < 998244353)) (PreH3 : (0 <= ff)) (PreH4 : (ff < 998244353)) (PreH5 : (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m 1 1 cc ff )) (PreH6 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH7 : (((@Zlength (@list Z)) (r0)) = n)) (PreH8 : (((@Zlength (@list Z)) (d0)) = n)) (PreH9 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000)) (PreH14 : (0 <= c_scale)) (PreH15 : (c_scale <= 1)) (PreH16 : (0 <= f_scale)) (PreH17 : (f_scale <= 1)) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  TT && emp 
|--
  “ (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m c_scale f_scale (c_scale * cc ) (f_scale * ff ) ) ”
  &&  emp
).

Definition plant_solve_return_wit_1_split_goal_1 :=
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (n: Z) (m: Z) (c_scale: Z) (f_scale: Z) (cc: Z) (ff: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= cc)) (PreH2 : (cc < 998244353)) (PreH3 : (0 <= ff)) (PreH4 : (ff < 998244353)) (PreH5 : (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m 1 1 cc ff )) (PreH6 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH7 : (((@Zlength (@list Z)) (r0)) = n)) (PreH8 : (((@Zlength (@list Z)) (d0)) = n)) (PreH9 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH10 : (1 <= n)) (PreH11 : (n <= 1000)) (PreH12 : (1 <= m)) (PreH13 : (m <= 1000)) (PreH14 : (0 <= c_scale)) (PreH15 : (c_scale <= 1)) (PreH16 : (0 <= f_scale)) (PreH17 : (f_scale <= 1)) (PreH18 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  (PlantSpec (PlantGardenRows (bytes) (n) (m)) n m c_scale f_scale (c_scale * cc ) (f_scale * ff ) )
.

Definition plant_solve_partial_solve_wit_1 :=
forall (bytes: (@list Z)) (r0: (@list (@list Z))) (d0: (@list (@list Z))) (oldc: Z) (oldf: Z) (n: Z) (m: Z) (c_scale: Z) (f_scale: Z) (garden: Z) (rightward: Z) (downward: Z) (count_c: Z) (count_f: Z)  `(Inhabited (@list Z)) (PreH1 : (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m )) (PreH2 : (((@Zlength (@list Z)) (r0)) = n)) (PreH3 : (((@Zlength (@list Z)) (d0)) = n)) (PreH4 : forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (0 <= c_scale)) (PreH10 : (c_scale <= 1)) (PreH11 : (0 <= f_scale)) (PreH12 : (f_scale <= 1)) (PreH13 : (PlantCells (PlantGardenRows (bytes) (n) (m)) n m )),
  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r0 )
  **  (IntArray2.full downward n m d0 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
|--
  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (((@Zlength (@list Z)) (r0)) = n) ”
  &&  “ (((@Zlength (@list Z)) (d0)) = n) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (PlantGardenLayout bytes (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  “ (((@Zlength (@list Z)) (r0)) = n) ”
  &&  “ (((@Zlength (@list Z)) (d0)) = n) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x < n)) -> ((((@Zlength Z) ((Znth x r0 inhabitant))) = m) /\ (((@Zlength Z) ((Znth x d0 inhabitant))) = m))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (0 <= c_scale) ”
  &&  “ (c_scale <= 1) ”
  &&  “ (0 <= f_scale) ”
  &&  “ (f_scale <= 1) ”
  &&  “ (PlantCells (PlantGardenRows (bytes) (n) (m)) n m ) ”
  &&  (CharArray.full garden (n * (m + 1 ) ) bytes )
  **  (IntArray2.full rightward n m r0 )
  **  (IntArray2.full downward n m d0 )
  **  ((count_c) # Int64  |-> oldc)
  **  ((count_f) # Int64  |-> oldf)
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_plant_read_safety_wit_1 : plant_read_safety_wit_1.
Axiom proof_of_plant_read_safety_wit_2 : plant_read_safety_wit_2.
Axiom proof_of_plant_read_return_wit_1 : plant_read_return_wit_1.
Axiom proof_of_plant_read_partial_solve_wit_1 : plant_read_partial_solve_wit_1.
Axiom proof_of_plant_write_safety_wit_1 : plant_write_safety_wit_1.
Axiom proof_of_plant_write_safety_wit_2 : plant_write_safety_wit_2.
Axiom proof_of_plant_write_return_wit_1 : plant_write_return_wit_1.
Axiom proof_of_plant_write_partial_solve_wit_1 : plant_write_partial_solve_wit_1.
Axiom proof_of_count_patterns_safety_wit_1 : count_patterns_safety_wit_1.
Axiom proof_of_count_patterns_safety_wit_2 : count_patterns_safety_wit_2.
Axiom proof_of_count_patterns_safety_wit_3 : count_patterns_safety_wit_3.
Axiom proof_of_count_patterns_safety_wit_4 : count_patterns_safety_wit_4.
Axiom proof_of_count_patterns_safety_wit_5 : count_patterns_safety_wit_5.
Axiom proof_of_count_patterns_safety_wit_6 : count_patterns_safety_wit_6.
Axiom proof_of_count_patterns_safety_wit_7 : count_patterns_safety_wit_7.
Axiom proof_of_count_patterns_safety_wit_8 : count_patterns_safety_wit_8.
Axiom proof_of_count_patterns_safety_wit_9 : count_patterns_safety_wit_9.
Axiom proof_of_count_patterns_safety_wit_10 : count_patterns_safety_wit_10.
Axiom proof_of_count_patterns_safety_wit_11 : count_patterns_safety_wit_11.
Axiom proof_of_count_patterns_safety_wit_12 : count_patterns_safety_wit_12.
Axiom proof_of_count_patterns_safety_wit_13 : count_patterns_safety_wit_13.
Axiom proof_of_count_patterns_safety_wit_14 : count_patterns_safety_wit_14.
Axiom proof_of_count_patterns_safety_wit_15 : count_patterns_safety_wit_15.
Axiom proof_of_count_patterns_safety_wit_16 : count_patterns_safety_wit_16.
Axiom proof_of_count_patterns_safety_wit_17 : count_patterns_safety_wit_17.
Axiom proof_of_count_patterns_safety_wit_18 : count_patterns_safety_wit_18.
Axiom proof_of_count_patterns_safety_wit_19 : count_patterns_safety_wit_19.
Axiom proof_of_count_patterns_safety_wit_20 : count_patterns_safety_wit_20.
Axiom proof_of_count_patterns_safety_wit_21 : count_patterns_safety_wit_21.
Axiom proof_of_count_patterns_safety_wit_22 : count_patterns_safety_wit_22.
Axiom proof_of_count_patterns_safety_wit_23 : count_patterns_safety_wit_23.
Axiom proof_of_count_patterns_safety_wit_24 : count_patterns_safety_wit_24.
Axiom proof_of_count_patterns_safety_wit_25 : count_patterns_safety_wit_25.
Axiom proof_of_count_patterns_safety_wit_26 : count_patterns_safety_wit_26.
Axiom proof_of_count_patterns_safety_wit_27 : count_patterns_safety_wit_27.
Axiom proof_of_count_patterns_safety_wit_28 : count_patterns_safety_wit_28.
Axiom proof_of_count_patterns_safety_wit_29 : count_patterns_safety_wit_29.
Axiom proof_of_count_patterns_safety_wit_30 : count_patterns_safety_wit_30.
Axiom proof_of_count_patterns_safety_wit_31 : count_patterns_safety_wit_31.
Axiom proof_of_count_patterns_safety_wit_32 : count_patterns_safety_wit_32.
Axiom proof_of_count_patterns_safety_wit_33 : count_patterns_safety_wit_33.
Axiom proof_of_count_patterns_safety_wit_34 : count_patterns_safety_wit_34.
Axiom proof_of_count_patterns_safety_wit_35 : count_patterns_safety_wit_35.
Axiom proof_of_count_patterns_safety_wit_36 : count_patterns_safety_wit_36.
Axiom proof_of_count_patterns_safety_wit_37 : count_patterns_safety_wit_37.
Axiom proof_of_count_patterns_safety_wit_38 : count_patterns_safety_wit_38.
Axiom proof_of_count_patterns_safety_wit_39 : count_patterns_safety_wit_39.
Axiom proof_of_count_patterns_safety_wit_40 : count_patterns_safety_wit_40.
Axiom proof_of_count_patterns_safety_wit_41 : count_patterns_safety_wit_41.
Axiom proof_of_count_patterns_safety_wit_42 : count_patterns_safety_wit_42.
Axiom proof_of_count_patterns_safety_wit_43 : count_patterns_safety_wit_43.
Axiom proof_of_count_patterns_safety_wit_44 : count_patterns_safety_wit_44.
Axiom proof_of_count_patterns_safety_wit_45 : count_patterns_safety_wit_45.
Axiom proof_of_count_patterns_safety_wit_46 : count_patterns_safety_wit_46.
Axiom proof_of_count_patterns_safety_wit_47 : count_patterns_safety_wit_47.
Axiom proof_of_count_patterns_safety_wit_48 : count_patterns_safety_wit_48.
Axiom proof_of_count_patterns_safety_wit_49 : count_patterns_safety_wit_49.
Axiom proof_of_count_patterns_safety_wit_50 : count_patterns_safety_wit_50.
Axiom proof_of_count_patterns_safety_wit_51 : count_patterns_safety_wit_51.
Axiom proof_of_count_patterns_safety_wit_52 : count_patterns_safety_wit_52.
Axiom proof_of_count_patterns_safety_wit_53 : count_patterns_safety_wit_53.
Axiom proof_of_count_patterns_safety_wit_54 : count_patterns_safety_wit_54.
Axiom proof_of_count_patterns_safety_wit_55 : count_patterns_safety_wit_55.
Axiom proof_of_count_patterns_safety_wit_56 : count_patterns_safety_wit_56.
Axiom proof_of_count_patterns_safety_wit_57 : count_patterns_safety_wit_57.
Axiom proof_of_count_patterns_safety_wit_58 : count_patterns_safety_wit_58.
Axiom proof_of_count_patterns_safety_wit_59 : count_patterns_safety_wit_59.
Axiom proof_of_count_patterns_safety_wit_60 : count_patterns_safety_wit_60.
Axiom proof_of_count_patterns_safety_wit_61 : count_patterns_safety_wit_61.
Axiom proof_of_count_patterns_safety_wit_62 : count_patterns_safety_wit_62.
Axiom proof_of_count_patterns_safety_wit_63 : count_patterns_safety_wit_63.
Axiom proof_of_count_patterns_safety_wit_64 : count_patterns_safety_wit_64.
Axiom proof_of_count_patterns_safety_wit_65 : count_patterns_safety_wit_65.
Axiom proof_of_count_patterns_safety_wit_66 : count_patterns_safety_wit_66.
Axiom proof_of_count_patterns_safety_wit_67 : count_patterns_safety_wit_67.
Axiom proof_of_count_patterns_safety_wit_68 : count_patterns_safety_wit_68.
Axiom proof_of_count_patterns_safety_wit_69 : count_patterns_safety_wit_69.
Axiom proof_of_count_patterns_safety_wit_70 : count_patterns_safety_wit_70.
Axiom proof_of_count_patterns_safety_wit_71 : count_patterns_safety_wit_71.
Axiom proof_of_count_patterns_safety_wit_72 : count_patterns_safety_wit_72.
Axiom proof_of_count_patterns_safety_wit_73 : count_patterns_safety_wit_73.
Axiom proof_of_count_patterns_safety_wit_74 : count_patterns_safety_wit_74.
Axiom proof_of_count_patterns_safety_wit_75 : count_patterns_safety_wit_75.
Axiom proof_of_count_patterns_safety_wit_76 : count_patterns_safety_wit_76.
Axiom proof_of_count_patterns_safety_wit_77 : count_patterns_safety_wit_77.
Axiom proof_of_count_patterns_safety_wit_78 : count_patterns_safety_wit_78.
Axiom proof_of_count_patterns_safety_wit_79 : count_patterns_safety_wit_79.
Axiom proof_of_count_patterns_safety_wit_80 : count_patterns_safety_wit_80.
Axiom proof_of_count_patterns_safety_wit_81 : count_patterns_safety_wit_81.
Axiom proof_of_count_patterns_safety_wit_82 : count_patterns_safety_wit_82.
Axiom proof_of_count_patterns_safety_wit_83 : count_patterns_safety_wit_83.
Axiom proof_of_count_patterns_safety_wit_84 : count_patterns_safety_wit_84.
Axiom proof_of_count_patterns_safety_wit_85 : count_patterns_safety_wit_85.
Axiom proof_of_count_patterns_safety_wit_86 : count_patterns_safety_wit_86.
Axiom proof_of_count_patterns_safety_wit_87 : count_patterns_safety_wit_87.
Axiom proof_of_count_patterns_safety_wit_88 : count_patterns_safety_wit_88.
Axiom proof_of_count_patterns_safety_wit_89 : count_patterns_safety_wit_89.
Axiom proof_of_count_patterns_safety_wit_90 : count_patterns_safety_wit_90.
Axiom proof_of_count_patterns_safety_wit_91 : count_patterns_safety_wit_91.
Axiom proof_of_count_patterns_safety_wit_92 : count_patterns_safety_wit_92.
Axiom proof_of_count_patterns_safety_wit_93 : count_patterns_safety_wit_93.
Axiom proof_of_count_patterns_safety_wit_94 : count_patterns_safety_wit_94.
Axiom proof_of_count_patterns_safety_wit_95 : count_patterns_safety_wit_95.
Axiom proof_of_count_patterns_safety_wit_96 : count_patterns_safety_wit_96.
Axiom proof_of_count_patterns_safety_wit_97 : count_patterns_safety_wit_97.
Axiom proof_of_count_patterns_safety_wit_98 : count_patterns_safety_wit_98.
Axiom proof_of_count_patterns_safety_wit_99 : count_patterns_safety_wit_99.
Axiom proof_of_count_patterns_safety_wit_100 : count_patterns_safety_wit_100.
Axiom proof_of_count_patterns_safety_wit_101 : count_patterns_safety_wit_101.
Axiom proof_of_count_patterns_safety_wit_102 : count_patterns_safety_wit_102.
Axiom proof_of_count_patterns_safety_wit_103 : count_patterns_safety_wit_103.
Axiom proof_of_count_patterns_safety_wit_104 : count_patterns_safety_wit_104.
Axiom proof_of_count_patterns_safety_wit_105 : count_patterns_safety_wit_105.
Axiom proof_of_count_patterns_safety_wit_106 : count_patterns_safety_wit_106.
Axiom proof_of_count_patterns_safety_wit_107 : count_patterns_safety_wit_107.
Axiom proof_of_count_patterns_safety_wit_108 : count_patterns_safety_wit_108.
Axiom proof_of_count_patterns_safety_wit_109 : count_patterns_safety_wit_109.
Axiom proof_of_count_patterns_safety_wit_110 : count_patterns_safety_wit_110.
Axiom proof_of_count_patterns_safety_wit_111 : count_patterns_safety_wit_111.
Axiom proof_of_count_patterns_safety_wit_112 : count_patterns_safety_wit_112.
Axiom proof_of_count_patterns_safety_wit_113 : count_patterns_safety_wit_113.
Axiom proof_of_count_patterns_safety_wit_114 : count_patterns_safety_wit_114.
Axiom proof_of_count_patterns_safety_wit_115 : count_patterns_safety_wit_115.
Axiom proof_of_count_patterns_safety_wit_116 : count_patterns_safety_wit_116.
Axiom proof_of_count_patterns_safety_wit_117 : count_patterns_safety_wit_117.
Axiom proof_of_count_patterns_safety_wit_118 : count_patterns_safety_wit_118.
Axiom proof_of_count_patterns_safety_wit_119 : count_patterns_safety_wit_119.
Axiom proof_of_count_patterns_safety_wit_120 : count_patterns_safety_wit_120.
Axiom proof_of_count_patterns_safety_wit_121 : count_patterns_safety_wit_121.
Axiom proof_of_count_patterns_safety_wit_122 : count_patterns_safety_wit_122.
Axiom proof_of_count_patterns_safety_wit_123 : count_patterns_safety_wit_123.
Axiom proof_of_count_patterns_safety_wit_124 : count_patterns_safety_wit_124.
Axiom proof_of_count_patterns_safety_wit_125 : count_patterns_safety_wit_125.
Axiom proof_of_count_patterns_safety_wit_126 : count_patterns_safety_wit_126.
Axiom proof_of_count_patterns_safety_wit_127 : count_patterns_safety_wit_127.
Axiom proof_of_count_patterns_safety_wit_128 : count_patterns_safety_wit_128.
Axiom proof_of_count_patterns_safety_wit_129 : count_patterns_safety_wit_129.
Axiom proof_of_count_patterns_safety_wit_130 : count_patterns_safety_wit_130.
Axiom proof_of_count_patterns_safety_wit_131 : count_patterns_safety_wit_131.
Axiom proof_of_count_patterns_safety_wit_132 : count_patterns_safety_wit_132.
Axiom proof_of_count_patterns_safety_wit_133 : count_patterns_safety_wit_133.
Axiom proof_of_count_patterns_safety_wit_134 : count_patterns_safety_wit_134.
Axiom proof_of_count_patterns_safety_wit_135 : count_patterns_safety_wit_135.
Axiom proof_of_count_patterns_safety_wit_136 : count_patterns_safety_wit_136.
Axiom proof_of_count_patterns_safety_wit_137 : count_patterns_safety_wit_137.
Axiom proof_of_count_patterns_safety_wit_138 : count_patterns_safety_wit_138.
Axiom proof_of_count_patterns_safety_wit_139 : count_patterns_safety_wit_139.
Axiom proof_of_count_patterns_safety_wit_140 : count_patterns_safety_wit_140.
Axiom proof_of_count_patterns_safety_wit_141 : count_patterns_safety_wit_141.
Axiom proof_of_count_patterns_safety_wit_142 : count_patterns_safety_wit_142.
Axiom proof_of_count_patterns_safety_wit_143 : count_patterns_safety_wit_143.
Axiom proof_of_count_patterns_safety_wit_144 : count_patterns_safety_wit_144.
Axiom proof_of_count_patterns_safety_wit_145 : count_patterns_safety_wit_145.
Axiom proof_of_count_patterns_safety_wit_146 : count_patterns_safety_wit_146.
Axiom proof_of_count_patterns_safety_wit_147 : count_patterns_safety_wit_147.
Axiom proof_of_count_patterns_safety_wit_148 : count_patterns_safety_wit_148.
Axiom proof_of_count_patterns_safety_wit_149 : count_patterns_safety_wit_149.
Axiom proof_of_count_patterns_safety_wit_150 : count_patterns_safety_wit_150.
Axiom proof_of_count_patterns_safety_wit_151 : count_patterns_safety_wit_151.
Axiom proof_of_count_patterns_entail_wit_1 : count_patterns_entail_wit_1.
Axiom proof_of_count_patterns_entail_wit_2 : count_patterns_entail_wit_2.
Axiom proof_of_count_patterns_entail_wit_3 : count_patterns_entail_wit_3.
Axiom proof_of_count_patterns_entail_wit_4_1 : count_patterns_entail_wit_4_1.
Axiom proof_of_count_patterns_entail_wit_4_2 : count_patterns_entail_wit_4_2.
Axiom proof_of_count_patterns_entail_wit_4_3 : count_patterns_entail_wit_4_3.
Axiom proof_of_count_patterns_entail_wit_4_4 : count_patterns_entail_wit_4_4.
Axiom proof_of_count_patterns_entail_wit_4_5 : count_patterns_entail_wit_4_5.
Axiom proof_of_count_patterns_entail_wit_4_6 : count_patterns_entail_wit_4_6.
Axiom proof_of_count_patterns_entail_wit_4_7 : count_patterns_entail_wit_4_7.
Axiom proof_of_count_patterns_entail_wit_4_8 : count_patterns_entail_wit_4_8.
Axiom proof_of_count_patterns_entail_wit_4_9 : count_patterns_entail_wit_4_9.
Axiom proof_of_count_patterns_entail_wit_4_10 : count_patterns_entail_wit_4_10.
Axiom proof_of_count_patterns_entail_wit_5 : count_patterns_entail_wit_5.
Axiom proof_of_count_patterns_entail_wit_6 : count_patterns_entail_wit_6.
Axiom proof_of_count_patterns_entail_wit_7_1 : count_patterns_entail_wit_7_1.
Axiom proof_of_count_patterns_entail_wit_7_2 : count_patterns_entail_wit_7_2.
Axiom proof_of_count_patterns_entail_wit_7_3 : count_patterns_entail_wit_7_3.
Axiom proof_of_count_patterns_entail_wit_7_4 : count_patterns_entail_wit_7_4.
Axiom proof_of_count_patterns_entail_wit_8 : count_patterns_entail_wit_8.
Axiom proof_of_count_patterns_return_wit_1 : count_patterns_return_wit_1.
Axiom proof_of_count_patterns_partial_solve_wit_1 : count_patterns_partial_solve_wit_1.
Axiom proof_of_count_patterns_partial_solve_wit_2 : count_patterns_partial_solve_wit_2.
Axiom proof_of_count_patterns_partial_solve_wit_3 : count_patterns_partial_solve_wit_3.
Axiom proof_of_count_patterns_partial_solve_wit_4 : count_patterns_partial_solve_wit_4.
Axiom proof_of_count_patterns_partial_solve_wit_5 : count_patterns_partial_solve_wit_5.
Axiom proof_of_count_patterns_partial_solve_wit_6 : count_patterns_partial_solve_wit_6.
Axiom proof_of_count_patterns_partial_solve_wit_7 : count_patterns_partial_solve_wit_7.
Axiom proof_of_count_patterns_partial_solve_wit_8 : count_patterns_partial_solve_wit_8.
Axiom proof_of_count_patterns_partial_solve_wit_9 : count_patterns_partial_solve_wit_9.
Axiom proof_of_count_patterns_partial_solve_wit_10 : count_patterns_partial_solve_wit_10.
Axiom proof_of_count_patterns_partial_solve_wit_11 : count_patterns_partial_solve_wit_11.
Axiom proof_of_count_patterns_partial_solve_wit_12 : count_patterns_partial_solve_wit_12.
Axiom proof_of_count_patterns_partial_solve_wit_13 : count_patterns_partial_solve_wit_13.
Axiom proof_of_count_patterns_partial_solve_wit_14 : count_patterns_partial_solve_wit_14.
Axiom proof_of_count_patterns_partial_solve_wit_15 : count_patterns_partial_solve_wit_15.
Axiom proof_of_count_patterns_partial_solve_wit_16 : count_patterns_partial_solve_wit_16.
Axiom proof_of_count_patterns_partial_solve_wit_17 : count_patterns_partial_solve_wit_17.
Axiom proof_of_count_patterns_partial_solve_wit_18 : count_patterns_partial_solve_wit_18.
Axiom proof_of_count_patterns_partial_solve_wit_19 : count_patterns_partial_solve_wit_19.
Axiom proof_of_count_patterns_partial_solve_wit_20 : count_patterns_partial_solve_wit_20.
Axiom proof_of_count_patterns_partial_solve_wit_21 : count_patterns_partial_solve_wit_21.
Axiom proof_of_count_patterns_partial_solve_wit_22 : count_patterns_partial_solve_wit_22.
Axiom proof_of_count_patterns_partial_solve_wit_23 : count_patterns_partial_solve_wit_23.
Axiom proof_of_count_patterns_partial_solve_wit_24 : count_patterns_partial_solve_wit_24.
Axiom proof_of_plant_solve_safety_wit_1 : plant_solve_safety_wit_1.
Axiom proof_of_plant_solve_safety_wit_2 : plant_solve_safety_wit_2.
Axiom proof_of_plant_solve_return_wit_1 : plant_solve_return_wit_1.
Axiom proof_of_plant_solve_partial_solve_wit_1 : plant_solve_partial_solve_wit_1.

End VC_Correct.
