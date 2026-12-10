theory IntPtrArray2D_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_int_ptr_array2.int_ptr_array2_strategy_goal"
begin

named_theorems IntPtrArray2D_goal_vc_proofs "Primary VC proofs"

locale IntPtrArray2D_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation max_fill_safety_wit_1 :: "bool" where
  "max_fill_safety_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) default__List_Z.
      ((0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> i_id464::int. (\<forall> j::int. (((((0 <= i_id464) & (i_id464 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id464 rows default__List_Z) 0)) & ((Znth j (Znth i_id464 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''out'') # INT |->_)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_2 :: "bool" where
  "max_fill_safety_wit_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) default__List_Z.
      ((0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> i_id467::int. (\<forall> j::int. (((((0 <= i_id467) & (i_id467 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id467 rows default__List_Z) 0)) & ((Znth j (Znth i_id467 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''out'') # INT |-> 0)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_3 :: "bool" where
  "max_fill_safety_wit_3 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (out::int) default__List_Z.
      ((i < grid_rows) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id470::int. (\<forall> c::int. (((((0 <= r_id470) & (r_id470 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id470 rows default__List_Z) 0)) & ((Znth c (Znth r_id470 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''sum'') # INT |->_)
  ** (&(''i'') # INT |-> i)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''out'') # INT |-> out)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_4 :: "bool" where
  "max_fill_safety_wit_4 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id473::int. (\<forall> c::int. (((((0 <= r_id473) & (r_id473 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id473 rows default__List_Z) 0)) & ((Znth c (Znth r_id473 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      (sum = 0) \<longrightarrow>
      ((  (&(''j'') # INT |->_)
  ** (&(''i'') # INT |-> i)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_5 :: "bool" where
  "max_fill_safety_wit_5 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id476::int. (\<forall> c::int. (((((0 <= r_id476) & (r_id476 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id476 rows default__List_Z) 0)) & ((Znth c (Znth r_id476 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))
  ** (&(''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_6 :: "bool" where
  "max_fill_safety_wit_6 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id479::int. (\<forall> c::int. (((((0 <= r_id479) & (r_id479 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id479 rows default__List_Z) 0)) & ((Znth c (Znth r_id479 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))
  ** (&(''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_7 :: "bool" where
  "max_fill_safety_wit_7 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id482::int. (\<forall> c::int. (((((0 <= r_id482) & (r_id482 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id482 rows default__List_Z) 0)) & ((Znth c (Znth r_id482 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id484::int. (((0 <= r_id484) & (r_id484 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id484 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id485::int. (\<forall> c_id486::int. (((((0 <= r_id485) & (r_id485 < grid_rows)) & (0 <= c_id486)) & (c_id486 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id486 (Znth r_id485 rows default__List_Z) 0)) & ((Znth c_id486 (Znth r_id485 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation max_fill_safety_wit_7_split_goal_1 :: "bool" where
  "max_fill_safety_wit_7_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id488::int. (\<forall> c::int. (((((0 <= r_id488) & (r_id488 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id488 rows default__List_Z) 0)) & ((Znth c (Znth r_id488 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_7_split_goal_2 :: "bool" where
  "max_fill_safety_wit_7_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id491::int. (\<forall> c::int. (((((0 <= r_id491) & (r_id491 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id491 rows default__List_Z) 0)) & ((Znth c (Znth r_id491 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  \<lceil>((INT_MIN) <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_8 :: "bool" where
  "max_fill_safety_wit_8 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id494::int. (\<forall> c::int. (((((0 <= r_id494) & (r_id494 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id494 rows default__List_Z) 0)) & ((Znth c (Znth r_id494 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_9 :: "bool" where
  "max_fill_safety_wit_9 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id497::int. (\<forall> c::int. (((((0 <= r_id497) & (r_id497 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id497 rows default__List_Z) 0)) & ((Znth c (Znth r_id497 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id499::int. (((0 <= r_id499) & (r_id499 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id499 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id500::int. (\<forall> c_id501::int. (((((0 <= r_id500) & (r_id500 < grid_rows)) & (0 <= c_id501)) & (c_id501 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id501 (Znth r_id500 rows default__List_Z) 0)) & ((Znth c_id501 (Znth r_id500 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p)))))"

abbreviation max_fill_safety_wit_9_split_goal_1 :: "bool" where
  "max_fill_safety_wit_9_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id503::int. (\<forall> c::int. (((((0 <= r_id503) & (r_id503 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id503 rows default__List_Z) 0)) & ((Znth c (Znth r_id503 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_9_split_goal_2 :: "bool" where
  "max_fill_safety_wit_9_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id506::int. (\<forall> c::int. (((((0 <= r_id506) & (r_id506 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id506 rows default__List_Z) 0)) & ((Znth c (Znth r_id506 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((INT_MIN) <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_10 :: "bool" where
  "max_fill_safety_wit_10 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id509::int. (\<forall> c::int. (((((0 <= r_id509) & (r_id509 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id509 rows default__List_Z) 0)) & ((Znth c (Znth r_id509 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((((sum - 1) \<div> capacity) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((sum - 1) \<div> capacity) + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id511::int. (((0 <= r_id511) & (r_id511 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id511 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id512::int. (\<forall> c_id513::int. (((((0 <= r_id512) & (r_id512 < grid_rows)) & (0 <= c_id513)) & (c_id513 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id513 (Znth r_id512 rows default__List_Z) 0)) & ((Znth c_id513 (Znth r_id512 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((((sum - 1) \<div> capacity) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((sum - 1) \<div> capacity) + 1))\<rceil>\<^sub>p)))))"

abbreviation max_fill_safety_wit_10_split_goal_1 :: "bool" where
  "max_fill_safety_wit_10_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id515::int. (\<forall> c::int. (((((0 <= r_id515) & (r_id515 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id515 rows default__List_Z) 0)) & ((Znth c (Znth r_id515 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((((sum - 1) \<div> capacity) + 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_10_split_goal_2 :: "bool" where
  "max_fill_safety_wit_10_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id518::int. (\<forall> c::int. (((((0 <= r_id518) & (r_id518 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id518 rows default__List_Z) 0)) & ((Znth c (Znth r_id518 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((INT_MIN) <= (((sum - 1) \<div> capacity) + 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_11 :: "bool" where
  "max_fill_safety_wit_11 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id521::int. (\<forall> c::int. (((((0 <= r_id521) & (r_id521 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id521 rows default__List_Z) 0)) & ((Znth c (Znth r_id521 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(((sum - 1) ~= (INT_MIN)) | (capacity ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(capacity ~= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_12 :: "bool" where
  "max_fill_safety_wit_12 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id524::int. (\<forall> c::int. (((((0 <= r_id524) & (r_id524 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id524 rows default__List_Z) 0)) & ((Znth c (Znth r_id524 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((sum - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (sum - 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_13 :: "bool" where
  "max_fill_safety_wit_13 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id527::int. (\<forall> c::int. (((((0 <= r_id527) & (r_id527 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id527 rows default__List_Z) 0)) & ((Znth c (Znth r_id527 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_14 :: "bool" where
  "max_fill_safety_wit_14 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id530::int. (\<forall> c::int. (((((0 <= r_id530) & (r_id530 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id530 rows default__List_Z) 0)) & ((Znth c (Znth r_id530 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_15 :: "bool" where
  "max_fill_safety_wit_15 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id533::int. (\<forall> c::int. (((((0 <= r_id533) & (r_id533 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id533 rows default__List_Z) 0)) & ((Znth c (Znth r_id533 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''out'') # INT |-> (out + (((sum - 1) \<div> capacity) + 1)))
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_16 :: "bool" where
  "max_fill_safety_wit_16 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id536::int. (\<forall> c::int. (((((0 <= r_id536) & (r_id536 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id536 rows default__List_Z) 0)) & ((Znth c (Znth r_id536 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''out'') # INT |-> (out + (((sum - 1) \<div> capacity) + 1)))
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_17 :: "bool" where
  "max_fill_safety_wit_17 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id539::int. (\<forall> c::int. (((((0 <= r_id539) & (r_id539 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id539 rows default__List_Z) 0)) & ((Znth c (Znth r_id539 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_safety_wit_18 :: "bool" where
  "max_fill_safety_wit_18 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id542::int. (\<forall> c::int. (((((0 <= r_id542) & (r_id542 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id542 rows default__List_Z) 0)) & ((Znth c (Znth r_id542 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''out'') # INT |-> out)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_entail_wit_1 :: "bool" where
  "max_fill_entail_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) default__List_Z.
      ((0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> i_id545::int. (\<forall> j::int. (((((0 <= i_id545) & (i_id545 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id545 rows default__List_Z) 0)) & ((Znth j (Znth i_id545 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id548::int. (\<forall> c::int. (((((0 <= r_id548) & (r_id548 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id548 rows default__List_Z) 0)) & ((Znth c (Znth r_id548 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (0 * grid_cols))\<rceil>\<^sub>p
  &&  (IntPtrArray2.full grid grid_rows rows)))))"

abbreviation max_fill_entail_wit_2 :: "bool" where
  "max_fill_entail_wit_2 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (out::int) default__List_Z.
      ((i < grid_rows) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id552::int. (\<forall> c::int. (((((0 <= r_id552) & (r_id552 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id552 rows default__List_Z) 0)) & ((Znth c (Znth r_id552 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.full grid grid_rows rows)) |-- (  EX row_ptr::int.
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id554::int. (((0 <= r_id554) & (r_id554 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id554 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id555::int. (\<forall> c_id556::int. (((((0 <= r_id555) & (r_id555 < grid_rows)) & (0 <= c_id556)) & (c_id556 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id556 (Znth r_id555 rows default__List_Z) 0)) & ((Znth c_id556 (Znth r_id555 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (out::int) (row_ptr_id550::int) default__List_Z.
      ((i < grid_rows) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id557::int. (((0 <= r_id557) & (r_id557 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id557 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id558::int. (\<forall> c_id559::int. (((((0 <= r_id558) & (r_id558 < grid_rows)) & (0 <= c_id559)) & (c_id559 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id559 (Znth r_id558 rows default__List_Z) 0)) & ((Znth c_id559 (Znth r_id558 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr_id550 (Zlength (Znth i rows default__List_Z)) (Znth i rows default__List_Z))
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr_id550 rows)) |-- (  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr_id550 rows)
  ** (IntArray.full row_ptr_id550 (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list))))))))"

abbreviation max_fill_entail_wit_2_split_goal_1 :: "bool" where
  "max_fill_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (out::int) (row_ptr::int) default__List_Z.
      ((i < grid_rows) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id561::int. (\<forall> c::int. (((((0 <= r_id561) & (r_id561 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id561 rows default__List_Z) 0)) & ((Znth c (Znth r_id561 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows default__List_Z)) (Znth i rows default__List_Z))
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)) |-- (  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p))))"

abbreviation max_fill_entail_wit_2_split_goal_spatial :: "bool" where
  "max_fill_entail_wit_2_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (out::int) (row_ptr::int) default__List_Z.
      ((i < grid_rows) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id564::int. (\<forall> c::int. (((((0 <= r_id564) & (r_id564 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id564 rows default__List_Z) 0)) & ((Znth c (Znth r_id564 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows default__List_Z)) (Znth i rows default__List_Z))
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)) |-- (  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))))))"

abbreviation max_fill_entail_wit_3 :: "bool" where
  "max_fill_entail_wit_3 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id567::int. (\<forall> c::int. (((((0 <= r_id567) & (r_id567 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id567 rows default__List_Z) 0)) & ((Znth c (Znth r_id567 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      (sum = 0) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  EX row_ptr_2::int.
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id569::int. (((0 <= r_id569) & (r_id569 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id569 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id570::int. (\<forall> c_id571::int. (((((0 <= r_id570) & (r_id570 < grid_rows)) & (0 <= c_id571)) & (c_id571 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id571 (Znth r_id570 rows default__List_Z) 0)) & ((Znth c_id571 (Znth r_id570 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr_2 rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr_2)
  ** (IntArray.full row_ptr_2 (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))))))"

abbreviation max_fill_entail_wit_4 :: "bool" where
  "max_fill_entail_wit_4 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id573::int. (\<forall> c::int. (((((0 <= r_id573) & (r_id573 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id573 rows default__List_Z) 0)) & ((Znth c (Znth r_id573 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)) |-- (  EX row_ptr_2::int.
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))\<rceil>\<^sub>p &&
  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id575::int. (((0 <= r_id575) & (r_id575 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id575 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id576::int. (\<forall> c_id577::int. (((((0 <= r_id576) & (r_id576 < grid_rows)) & (0 <= c_id577)) & (c_id577 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id577 (Znth r_id576 rows default__List_Z) 0)) & ((Znth c_id577 (Znth r_id576 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))\<rceil>\<^sub>p &&
  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr_2 rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr_2)
  ** (IntArray.full row_ptr_2 (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id578::int. (((0 <= r_id578) & (r_id578 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id578 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id579::int. (\<forall> c_id580::int. (((((0 <= r_id579) & (r_id579 < grid_rows)) & (0 <= c_id580)) & (c_id580 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id580 (Znth r_id579 rows default__List_Z) 0)) & ((Znth c_id580 (Znth r_id579 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))\<rceil>\<^sub>p &&
  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_fill_entail_wit_4_split_goal_1 :: "bool" where
  "max_fill_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id582::int. (\<forall> c::int. (((((0 <= r_id582) & (r_id582 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id582 rows default__List_Z) 0)) & ((Znth c (Znth r_id582 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= (j + 1))))"

abbreviation max_fill_entail_wit_4_split_goal_2 :: "bool" where
  "max_fill_entail_wit_4_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id585::int. (\<forall> c::int. (((((0 <= r_id585) & (r_id585 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id585 rows default__List_Z) 0)) & ((Znth c (Znth r_id585 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      (0 <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))))"

abbreviation max_fill_entail_wit_4_split_goal_3 :: "bool" where
  "max_fill_entail_wit_4_split_goal_3 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id588::int. (\<forall> c::int. (((((0 <= r_id588) & (r_id588 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id588 rows default__List_Z) 0)) & ((Znth c (Znth r_id588 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= grid_cols)))"

abbreviation max_fill_entail_wit_4_split_goal_4 :: "bool" where
  "max_fill_entail_wit_4_split_goal_4 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id591::int. (\<forall> c::int. (((((0 <= r_id591) & (r_id591 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id591 rows default__List_Z) 0)) & ((Znth c (Znth r_id591 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      (0 <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))))"

abbreviation max_fill_entail_wit_5 :: "bool" where
  "max_fill_entail_wit_5 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id594::int. (\<forall> c::int. (((((0 <= r_id594) & (r_id594 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id594 rows default__List_Z) 0)) & ((Znth c (Znth r_id594 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id596::int. (((0 <= r_id596) & (r_id596 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id596 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id597::int. (\<forall> c_id598::int. (((((0 <= r_id597) & (r_id597 < grid_rows)) & (0 <= c_id598)) & (c_id598 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id598 (Znth r_id597 rows default__List_Z) 0)) & ((Znth c_id598 (Znth r_id597 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p
  &&  (IntPtrArray2.full grid grid_rows rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id599::int. (((0 <= r_id599) & (r_id599 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id599 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id600::int. (\<forall> c_id601::int. (((((0 <= r_id600) & (r_id600 < grid_rows)) & (0 <= c_id601)) & (c_id601 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id601 (Znth r_id600 rows default__List_Z) 0)) & ((Znth c_id601 (Znth r_id600 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  (IntPtrArray2.full grid grid_rows rows))))))"

abbreviation max_fill_entail_wit_5_split_goal_spatial :: "bool" where
  "max_fill_entail_wit_5_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id603::int. (\<forall> c::int. (((((0 <= r_id603) & (r_id603 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id603 rows default__List_Z) 0)) & ((Znth c (Znth r_id603 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  (IntPtrArray2.full grid grid_rows rows)))))"

abbreviation max_fill_entail_wit_6_1 :: "bool" where
  "max_fill_entail_wit_6_1 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id606::int. (\<forall> c::int. (((((0 <= r_id606) & (r_id606 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id606 rows default__List_Z) 0)) & ((Znth c (Znth r_id606 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id608::int. (((0 <= r_id608) & (r_id608 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id608 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id609::int. (\<forall> c_id610::int. (((((0 <= r_id609) & (r_id609 < grid_rows)) & (0 <= c_id610)) & (c_id610 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id610 (Znth r_id609 rows default__List_Z) 0)) & ((Znth c_id610 (Znth r_id609 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p &&
  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= ((i + 1) * grid_cols))\<rceil>\<^sub>p
  &&  (IntPtrArray2.full grid grid_rows rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id611::int. (((0 <= r_id611) & (r_id611 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id611 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id612::int. (\<forall> c_id613::int. (((((0 <= r_id612) & (r_id612 < grid_rows)) & (0 <= c_id613)) & (c_id613 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id613 (Znth r_id612 rows default__List_Z) 0)) & ((Znth c_id613 (Znth r_id612 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= ((i + 1) * grid_cols))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_fill_entail_wit_6_1_split_goal_1 :: "bool" where
  "max_fill_entail_wit_6_1_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id615::int. (\<forall> c::int. (((((0 <= r_id615) & (r_id615 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id615 rows default__List_Z) 0)) & ((Znth c (Znth r_id615 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((out + (((sum - 1) \<div> capacity) + 1)) <= ((i + 1) * grid_cols))))"

abbreviation max_fill_entail_wit_6_1_split_goal_2 :: "bool" where
  "max_fill_entail_wit_6_1_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id618::int. (\<forall> c::int. (((((0 <= r_id618) & (r_id618 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id618 rows default__List_Z) 0)) & ((Znth c (Znth r_id618 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= (out + (((sum - 1) \<div> capacity) + 1)))))"

abbreviation max_fill_entail_wit_6_2 :: "bool" where
  "max_fill_entail_wit_6_2 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id621::int. (\<forall> c::int. (((((0 <= r_id621) & (r_id621 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id621 rows default__List_Z) 0)) & ((Znth c (Znth r_id621 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id623::int. (((0 <= r_id623) & (r_id623 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id623 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id624::int. (\<forall> c_id625::int. (((((0 <= r_id624) & (r_id624 < grid_rows)) & (0 <= c_id625)) & (c_id625 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id625 (Znth r_id624 rows default__List_Z) 0)) & ((Znth c_id625 (Znth r_id624 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= ((i + 1) * grid_cols))\<rceil>\<^sub>p
  &&  (IntPtrArray2.full grid grid_rows rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id626::int. (((0 <= r_id626) & (r_id626 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id626 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id627::int. (\<forall> c_id628::int. (((((0 <= r_id627) & (r_id627 < grid_rows)) & (0 <= c_id628)) & (c_id628 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id628 (Znth r_id627 rows default__List_Z) 0)) & ((Znth c_id628 (Znth r_id627 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(out <= ((i + 1) * grid_cols))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_fill_entail_wit_6_2_split_goal_1 :: "bool" where
  "max_fill_entail_wit_6_2_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id630::int. (\<forall> c::int. (((((0 <= r_id630) & (r_id630 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id630 rows default__List_Z) 0)) & ((Znth c (Znth r_id630 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (out <= ((i + 1) * grid_cols))))"

abbreviation max_fill_return_wit_1 :: "bool" where
  "max_fill_return_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (out::int) default__List_Z.
      ((i >= grid_rows) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= grid_rows) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id633::int. (\<forall> c::int. (((((0 <= r_id633) & (r_id633 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id633 rows default__List_Z) 0)) & ((Znth c (Znth r_id633 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.full grid grid_rows rows)) |-- (  (IntPtrArray2.full grid grid_rows rows)))))"

abbreviation max_fill_partial_solve_wit_1 :: "bool" where
  "max_fill_partial_solve_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (row_ptr::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id636::int. (\<forall> c::int. (((((0 <= r_id636) & (r_id636 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id636 rows default__List_Z) 0)) & ((Znth c (Znth r_id636 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(j < grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id638::int. (((0 <= r_id638) & (r_id638 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id638 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id639::int. (\<forall> c_id640::int. (((((0 <= r_id639) & (r_id639 < grid_rows)) & (0 <= c_id640)) & (c_id640 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id640 (Znth r_id639 rows default__List_Z) 0)) & ((Znth c_id640 (Znth r_id639 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= j)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  ((row_ptr + (j * sizeof(INT))) # INT |-> (Znth j (Znth i rows ([] :: int list) :: (int list)) 0))
  ** (IntArray.missing_i row_ptr j (0::int) (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * sizeof(PTR))) # PTR |-> row_ptr)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Znth", "Zlength", "IntArray.full", "IntPtrArray2.missing_i", "IntPtrArray2.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + IntPtrArray2D_goal_Operations  + int_ptr_array2_strategy_goal.int_ptr_array2_Strategy_Correct 
+
  assumes proof_of_max_fill_safety_wit_1: "max_fill_safety_wit_1"
  and proof_of_max_fill_safety_wit_2: "max_fill_safety_wit_2"
  and proof_of_max_fill_safety_wit_3: "max_fill_safety_wit_3"
  and proof_of_max_fill_safety_wit_4: "max_fill_safety_wit_4"
  and proof_of_max_fill_safety_wit_5: "max_fill_safety_wit_5"
  and proof_of_max_fill_safety_wit_6: "max_fill_safety_wit_6"
  and proof_of_max_fill_safety_wit_7: "max_fill_safety_wit_7"
  and proof_of_max_fill_safety_wit_8: "max_fill_safety_wit_8"
  and proof_of_max_fill_safety_wit_9: "max_fill_safety_wit_9"
  and proof_of_max_fill_safety_wit_10: "max_fill_safety_wit_10"
  and proof_of_max_fill_safety_wit_11: "max_fill_safety_wit_11"
  and proof_of_max_fill_safety_wit_12: "max_fill_safety_wit_12"
  and proof_of_max_fill_safety_wit_13: "max_fill_safety_wit_13"
  and proof_of_max_fill_safety_wit_14: "max_fill_safety_wit_14"
  and proof_of_max_fill_safety_wit_15: "max_fill_safety_wit_15"
  and proof_of_max_fill_safety_wit_16: "max_fill_safety_wit_16"
  and proof_of_max_fill_safety_wit_17: "max_fill_safety_wit_17"
  and proof_of_max_fill_safety_wit_18: "max_fill_safety_wit_18"
  and proof_of_max_fill_entail_wit_1: "max_fill_entail_wit_1"
  and proof_of_max_fill_entail_wit_2: "max_fill_entail_wit_2"
  and proof_of_max_fill_entail_wit_3: "max_fill_entail_wit_3"
  and proof_of_max_fill_entail_wit_4: "max_fill_entail_wit_4"
  and proof_of_max_fill_entail_wit_5: "max_fill_entail_wit_5"
  and proof_of_max_fill_entail_wit_6_1: "max_fill_entail_wit_6_1"
  and proof_of_max_fill_entail_wit_6_2: "max_fill_entail_wit_6_2"
  and proof_of_max_fill_return_wit_1: "max_fill_return_wit_1"
  and proof_of_max_fill_partial_solve_wit_1: "max_fill_partial_solve_wit_1"

end
