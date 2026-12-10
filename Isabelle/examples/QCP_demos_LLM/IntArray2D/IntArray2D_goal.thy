theory IntArray2D_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_array2.array2_strategy_goal"
begin

named_theorems IntArray2D_goal_vc_proofs "Primary VC proofs"

locale IntArray2D_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation max_fill_array2_safety_wit_1 :: "bool" where
  "max_fill_array2_safety_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) default__List_Z.
      ((0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> i_id437::int. (\<forall> j::int. (((((0 <= i_id437) & (i_id437 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id437 rows default__List_Z) 0)) & ((Znth j (Znth i_id437 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''out'') # INT |->_)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_2 :: "bool" where
  "max_fill_array2_safety_wit_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) default__List_Z.
      ((0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> i_id440::int. (\<forall> j::int. (((((0 <= i_id440) & (i_id440 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id440 rows default__List_Z) 0)) & ((Znth j (Znth i_id440 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''out'') # INT |-> 0)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''capacity'') # INT |-> capacity)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_3 :: "bool" where
  "max_fill_array2_safety_wit_3 \<equiv>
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
      (\<forall> r_id443::int. (\<forall> c::int. (((((0 <= r_id443) & (r_id443 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id443 rows default__List_Z) 0)) & ((Znth c (Znth r_id443 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''sum'') # INT |->_)
  ** (&(''i'') # INT |-> i)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_4 :: "bool" where
  "max_fill_array2_safety_wit_4 \<equiv>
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
      (\<forall> r_id446::int. (\<forall> c::int. (((((0 <= r_id446) & (r_id446 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id446 rows default__List_Z) 0)) & ((Znth c (Znth r_id446 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''j'') # INT |->_)
  ** (&(''sum'') # INT |-> 0)
  ** (&(''i'') # INT |-> i)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_5 :: "bool" where
  "max_fill_array2_safety_wit_5 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id449::int. (\<forall> c::int. (((((0 <= r_id449) & (r_id449 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id449 rows default__List_Z) 0)) & ((Znth c (Znth r_id449 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))
  ** (&(''out'') # INT |-> out)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_6 :: "bool" where
  "max_fill_array2_safety_wit_6 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id452::int. (\<forall> c::int. (((((0 <= r_id452) & (r_id452 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id452 rows default__List_Z) 0)) & ((Znth c (Znth r_id452 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))
  ** (&(''out'') # INT |-> out)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_7 :: "bool" where
  "max_fill_array2_safety_wit_7 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id455::int. (\<forall> c::int. (((((0 <= r_id455) & (r_id455 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id455 rows default__List_Z) 0)) & ((Znth c (Znth r_id455 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)) |-- (  \<lceil>((sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id457::int. (((0 <= r_id457) & (r_id457 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id457 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id458::int. (\<forall> c_id459::int. (((((0 <= r_id458) & (r_id458 < grid_rows)) & (0 <= c_id459)) & (c_id459 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id459 (Znth r_id458 rows default__List_Z) 0)) & ((Znth c_id459 (Znth r_id458 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)) |-- (  \<lceil>((sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))\<rceil>\<^sub>p)))))"

abbreviation max_fill_array2_safety_wit_7_split_goal_1 :: "bool" where
  "max_fill_array2_safety_wit_7_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id461::int. (\<forall> c::int. (((((0 <= r_id461) & (r_id461 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id461 rows default__List_Z) 0)) & ((Znth c (Znth r_id461 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)) |-- (  \<lceil>((sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_7_split_goal_2 :: "bool" where
  "max_fill_array2_safety_wit_7_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id464::int. (\<forall> c::int. (((((0 <= r_id464) & (r_id464 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id464 rows default__List_Z) 0)) & ((Znth c (Znth r_id464 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)) |-- (  \<lceil>((INT_MIN) <= (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_8 :: "bool" where
  "max_fill_array2_safety_wit_8 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id467::int. (\<forall> c::int. (((((0 <= r_id467) & (r_id467 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id467 rows default__List_Z) 0)) & ((Znth c (Znth r_id467 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''j'') # INT |-> j)
  ** (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((i * grid_cols) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * grid_cols))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_9 :: "bool" where
  "max_fill_array2_safety_wit_9 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id470::int. (\<forall> c::int. (((((0 <= r_id470) & (r_id470 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id470 rows default__List_Z) 0)) & ((Znth c (Znth r_id470 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_10 :: "bool" where
  "max_fill_array2_safety_wit_10 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id473::int. (\<forall> c::int. (((((0 <= r_id473) & (r_id473 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id473 rows default__List_Z) 0)) & ((Znth c (Znth r_id473 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id475::int. (((0 <= r_id475) & (r_id475 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id475 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id476::int. (\<forall> c_id477::int. (((((0 <= r_id476) & (r_id476 < grid_rows)) & (0 <= c_id477)) & (c_id477 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id477 (Znth r_id476 rows default__List_Z) 0)) & ((Znth c_id477 (Znth r_id476 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p)))))"

abbreviation max_fill_array2_safety_wit_10_split_goal_1 :: "bool" where
  "max_fill_array2_safety_wit_10_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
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
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_10_split_goal_2 :: "bool" where
  "max_fill_array2_safety_wit_10_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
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
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((INT_MIN) <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_11 :: "bool" where
  "max_fill_array2_safety_wit_11 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id485::int. (\<forall> c::int. (((((0 <= r_id485) & (r_id485 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id485 rows default__List_Z) 0)) & ((Znth c (Znth r_id485 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((((sum - 1) \<div> capacity) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((sum - 1) \<div> capacity) + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id487::int. (((0 <= r_id487) & (r_id487 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id487 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id488::int. (\<forall> c_id489::int. (((((0 <= r_id488) & (r_id488 < grid_rows)) & (0 <= c_id489)) & (c_id489 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id489 (Znth r_id488 rows default__List_Z) 0)) & ((Znth c_id489 (Znth r_id488 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((((sum - 1) \<div> capacity) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((sum - 1) \<div> capacity) + 1))\<rceil>\<^sub>p)))))"

abbreviation max_fill_array2_safety_wit_11_split_goal_1 :: "bool" where
  "max_fill_array2_safety_wit_11_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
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
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((((sum - 1) \<div> capacity) + 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_11_split_goal_2 :: "bool" where
  "max_fill_array2_safety_wit_11_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id494::int. (\<forall> c::int. (((((0 <= r_id494) & (r_id494 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id494 rows default__List_Z) 0)) & ((Znth c (Znth r_id494 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((INT_MIN) <= (((sum - 1) \<div> capacity) + 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_12 :: "bool" where
  "max_fill_array2_safety_wit_12 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id497::int. (\<forall> c::int. (((((0 <= r_id497) & (r_id497 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id497 rows default__List_Z) 0)) & ((Znth c (Znth r_id497 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(((sum - 1) ~= (INT_MIN)) | (capacity ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(capacity ~= 0)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_13 :: "bool" where
  "max_fill_array2_safety_wit_13 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id500::int. (\<forall> c::int. (((((0 <= r_id500) & (r_id500 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id500 rows default__List_Z) 0)) & ((Znth c (Znth r_id500 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((sum - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (sum - 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_14 :: "bool" where
  "max_fill_array2_safety_wit_14 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id503::int. (\<forall> c::int. (((((0 <= r_id503) & (r_id503 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id503 rows default__List_Z) 0)) & ((Znth c (Znth r_id503 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_15 :: "bool" where
  "max_fill_array2_safety_wit_15 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id506::int. (\<forall> c::int. (((((0 <= r_id506) & (r_id506 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id506 rows default__List_Z) 0)) & ((Znth c (Znth r_id506 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''sum'') # INT |-> sum)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_16 :: "bool" where
  "max_fill_array2_safety_wit_16 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id509::int. (\<forall> c::int. (((((0 <= r_id509) & (r_id509 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id509 rows default__List_Z) 0)) & ((Znth c (Znth r_id509 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''out'') # INT |-> (out + (((sum - 1) \<div> capacity) + 1)))
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_17 :: "bool" where
  "max_fill_array2_safety_wit_17 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id512::int. (\<forall> c::int. (((((0 <= r_id512) & (r_id512 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id512 rows default__List_Z) 0)) & ((Znth c (Znth r_id512 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''out'') # INT |-> (out + (((sum - 1) \<div> capacity) + 1)))
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_18 :: "bool" where
  "max_fill_array2_safety_wit_18 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id515::int. (\<forall> c::int. (((((0 <= r_id515) & (r_id515 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id515 rows default__List_Z) 0)) & ((Znth c (Znth r_id515 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_safety_wit_19 :: "bool" where
  "max_fill_array2_safety_wit_19 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id518::int. (\<forall> c::int. (((((0 <= r_id518) & (r_id518 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id518 rows default__List_Z) 0)) & ((Znth c (Znth r_id518 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (&(''grid_rows'') # INT |-> grid_rows)
  ** (&(''grid_cols'') # INT |-> grid_cols)
  ** (&(''grid'') # PTR |-> grid)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''out'') # INT |-> out)
  ** (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_entail_wit_1 :: "bool" where
  "max_fill_array2_entail_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) default__List_Z.
      ((0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < grid_rows)) \<longrightarrow> ((Zlength (Znth i rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> i_id521::int. (\<forall> j::int. (((((0 <= i_id521) & (i_id521 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id521 rows default__List_Z) 0)) & ((Znth j (Znth i_id521 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id524::int. (\<forall> c::int. (((((0 <= r_id524) & (r_id524 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id524 rows default__List_Z) 0)) & ((Znth c (Znth r_id524 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (0 * grid_cols))\<rceil>\<^sub>p
  &&  (IntArray2.full grid grid_rows grid_cols rows)))))"

abbreviation max_fill_array2_entail_wit_2 :: "bool" where
  "max_fill_array2_entail_wit_2 \<equiv>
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
      (\<forall> r_id527::int. (\<forall> c::int. (((((0 <= r_id527) & (r_id527 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id527 rows default__List_Z) 0)) & ((Znth c (Znth r_id527 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id529::int. (((0 <= r_id529) & (r_id529 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id529 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id530::int. (\<forall> c_id531::int. (((((0 <= r_id530) & (r_id530 < grid_rows)) & (0 <= c_id531)) & (c_id531 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id531 (Znth r_id530 rows default__List_Z) 0)) & ((Znth c_id531 (Znth r_id530 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  (IntArray2.full grid grid_rows grid_cols rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (out::int) default__List_Z.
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
      (\<forall> r_id532::int. (((0 <= r_id532) & (r_id532 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id532 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id533::int. (\<forall> c_id534::int. (((((0 <= r_id533) & (r_id533 < grid_rows)) & (0 <= c_id534)) & (c_id534 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id534 (Znth r_id533 rows default__List_Z) 0)) & ((Znth c_id534 (Znth r_id533 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_fill_array2_entail_wit_2_split_goal_1 :: "bool" where
  "max_fill_array2_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (out::int) default__List_Z.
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
      (\<forall> r_id536::int. (\<forall> c::int. (((((0 <= r_id536) & (r_id536 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id536 rows default__List_Z) 0)) & ((Znth c (Znth r_id536 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)))"

abbreviation max_fill_array2_entail_wit_3 :: "bool" where
  "max_fill_array2_entail_wit_3 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id539::int. (\<forall> c::int. (((((0 <= r_id539) & (r_id539 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id539 rows default__List_Z) 0)) & ((Znth c (Znth r_id539 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id541::int. (((0 <= r_id541) & (r_id541 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id541 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id542::int. (\<forall> c_id543::int. (((((0 <= r_id542) & (r_id542 < grid_rows)) & (0 <= c_id543)) & (c_id543 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id543 (Znth r_id542 rows default__List_Z) 0)) & ((Znth c_id543 (Znth r_id542 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))\<rceil>\<^sub>p &&
  \<lceil>((sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)) <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  (IntArray2.full grid grid_rows grid_cols rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      (((Znth j (Znth i rows default__List_Z) (0::int) :: int) <= INT_MAX) \<longrightarrow>
      ((Znth j (Znth i rows default__List_Z) (0::int) :: int) >= INT_MIN) \<longrightarrow>
      (j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id544::int. (((0 <= r_id544) & (r_id544 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id544 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id545::int. (\<forall> c_id546::int. (((((0 <= r_id545) & (r_id545 < grid_rows)) & (0 <= c_id546)) & (c_id546 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id546 (Znth r_id545 rows default__List_Z) 0)) & ((Znth c_id546 (Znth r_id545 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)) |-- (  \<lceil>((sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)) <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))\<rceil>\<^sub>p
  &&  (IntArray2.full grid grid_rows grid_cols rows))))))"

abbreviation max_fill_array2_entail_wit_3_split_goal_1 :: "bool" where
  "max_fill_array2_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      (((Znth j (Znth i rows default__List_Z) (0::int) :: int) <= INT_MAX) \<longrightarrow>
      ((Znth j (Znth i rows default__List_Z) (0::int) :: int) >= INT_MIN) \<longrightarrow>
      (j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id548::int. (\<forall> c::int. (((((0 <= r_id548) & (r_id548 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id548 rows default__List_Z) 0)) & ((Znth c (Znth r_id548 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)) |-- (  \<lceil>((sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_entail_wit_3_split_goal_2 :: "bool" where
  "max_fill_array2_entail_wit_3_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      (((Znth j (Znth i rows default__List_Z) (0::int) :: int) <= INT_MAX) \<longrightarrow>
      ((Znth j (Znth i rows default__List_Z) (0::int) :: int) >= INT_MIN) \<longrightarrow>
      (j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id551::int. (\<forall> c::int. (((((0 <= r_id551) & (r_id551 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id551 rows default__List_Z) 0)) & ((Znth c (Znth r_id551 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))\<rceil>\<^sub>p))))"

abbreviation max_fill_array2_entail_wit_3_split_goal_spatial :: "bool" where
  "max_fill_array2_entail_wit_3_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      (((Znth j (Znth i rows default__List_Z) (0::int) :: int) <= INT_MAX) \<longrightarrow>
      ((Znth j (Znth i rows default__List_Z) (0::int) :: int) >= INT_MIN) \<longrightarrow>
      (j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id554::int. (\<forall> c::int. (((((0 <= r_id554) & (r_id554 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id554 rows default__List_Z) 0)) & ((Znth c (Znth r_id554 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)) |-- (  (IntArray2.full grid grid_rows grid_cols rows)))))"

abbreviation max_fill_array2_entail_wit_4_1 :: "bool" where
  "max_fill_array2_entail_wit_4_1 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id557::int. (\<forall> c::int. (((((0 <= r_id557) & (r_id557 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id557 rows default__List_Z) 0)) & ((Znth c (Znth r_id557 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id559::int. (((0 <= r_id559) & (r_id559 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id559 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id560::int. (\<forall> c_id561::int. (((((0 <= r_id560) & (r_id560 < grid_rows)) & (0 <= c_id561)) & (c_id561 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id561 (Znth r_id560 rows default__List_Z) 0)) & ((Znth c_id561 (Znth r_id560 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p &&
  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= ((i + 1) * grid_cols))\<rceil>\<^sub>p
  &&  (IntArray2.full grid grid_rows grid_cols rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id562::int. (((0 <= r_id562) & (r_id562 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id562 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id563::int. (\<forall> c_id564::int. (((((0 <= r_id563) & (r_id563 < grid_rows)) & (0 <= c_id564)) & (c_id564 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id564 (Znth r_id563 rows default__List_Z) 0)) & ((Znth c_id564 (Znth r_id563 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((out + (((sum - 1) \<div> capacity) + 1)) <= ((i + 1) * grid_cols))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (out + (((sum - 1) \<div> capacity) + 1)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_fill_array2_entail_wit_4_1_split_goal_1 :: "bool" where
  "max_fill_array2_entail_wit_4_1_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id566::int. (\<forall> c::int. (((((0 <= r_id566) & (r_id566 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id566 rows default__List_Z) 0)) & ((Znth c (Znth r_id566 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((out + (((sum - 1) \<div> capacity) + 1)) <= ((i + 1) * grid_cols))))"

abbreviation max_fill_array2_entail_wit_4_1_split_goal_2 :: "bool" where
  "max_fill_array2_entail_wit_4_1_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum > 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id569::int. (\<forall> c::int. (((((0 <= r_id569) & (r_id569 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id569 rows default__List_Z) 0)) & ((Znth c (Znth r_id569 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      (0 <= (out + (((sum - 1) \<div> capacity) + 1)))))"

abbreviation max_fill_array2_entail_wit_4_2 :: "bool" where
  "max_fill_array2_entail_wit_4_2 \<equiv>
    (
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id572::int. (\<forall> c::int. (((((0 <= r_id572) & (r_id572 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id572 rows default__List_Z) 0)) & ((Znth c (Znth r_id572 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id574::int. (((0 <= r_id574) & (r_id574 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id574 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id575::int. (\<forall> c_id576::int. (((((0 <= r_id575) & (r_id575 < grid_rows)) & (0 <= c_id576)) & (c_id576 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id576 (Znth r_id575 rows default__List_Z) 0)) & ((Znth c_id576 (Znth r_id575 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= ((i + 1) * grid_cols))\<rceil>\<^sub>p
  &&  (IntArray2.full grid grid_rows grid_cols rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r_id577::int. (((0 <= r_id577) & (r_id577 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id577 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id578::int. (\<forall> c_id579::int. (((((0 <= r_id578) & (r_id578 < grid_rows)) & (0 <= c_id579)) & (c_id579 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id579 (Znth r_id578 rows default__List_Z) 0)) & ((Znth c_id579 (Znth r_id578 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(out <= ((i + 1) * grid_cols))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_fill_array2_entail_wit_4_2_split_goal_1 :: "bool" where
  "max_fill_array2_entail_wit_4_2_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((sum <= 0) \<longrightarrow>
      (j >= grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id581::int. (\<forall> c::int. (((((0 <= r_id581) & (r_id581 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id581 rows default__List_Z) 0)) & ((Znth c (Znth r_id581 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      (out <= ((i + 1) * grid_cols))))"

abbreviation max_fill_array2_return_wit_1 :: "bool" where
  "max_fill_array2_return_wit_1 \<equiv>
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
      (\<forall> r_id584::int. (\<forall> c::int. (((((0 <= r_id584) & (r_id584 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id584 rows default__List_Z) 0)) & ((Znth c (Znth r_id584 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray2.full grid grid_rows grid_cols rows)) |-- (  (IntArray2.full grid grid_rows grid_cols rows)))))"

abbreviation max_fill_array2_partial_solve_wit_1 :: "bool" where
  "max_fill_array2_partial_solve_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (j::int) (i::int) (sum::int) (out::int) default__List_Z.
      ((j < grid_cols) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= grid_cols) \<longrightarrow>
      (0 <= grid_rows) \<longrightarrow>
      (grid_rows <= 100) \<longrightarrow>
      (0 <= grid_cols) \<longrightarrow>
      (grid_cols <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 10) \<longrightarrow>
      ((Zlength rows) = grid_rows) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < grid_rows)) \<longrightarrow> ((Zlength (Znth r rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id587::int. (\<forall> c::int. (((((0 <= r_id587) & (r_id587 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id587 rows default__List_Z) 0)) & ((Znth c (Znth r_id587 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray2.full grid grid_rows grid_cols rows)) |-- (  \<lceil>(j < grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id589::int. (((0 <= r_id589) & (r_id589 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id589 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id590::int. (\<forall> c_id591::int. (((((0 <= r_id590) & (r_id590 < grid_rows)) & (0 <= c_id591)) & (c_id591 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id591 (Znth r_id590 rows default__List_Z) 0)) & ((Znth c_id591 (Znth r_id590 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= j)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  ((grid + (((i * grid_cols) + j) * sizeof(INT))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * sizeof(INT))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "Zlength", "replace_Znth", "IntArray.full", "Znth", "IntArray.missing_i", "IntArray2.missing_i", "IntArray2.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + IntArray2D_goal_Operations  + array2_strategy_goal.array2_Strategy_Correct 
+
  assumes proof_of_max_fill_array2_safety_wit_1: "max_fill_array2_safety_wit_1"
  and proof_of_max_fill_array2_safety_wit_2: "max_fill_array2_safety_wit_2"
  and proof_of_max_fill_array2_safety_wit_3: "max_fill_array2_safety_wit_3"
  and proof_of_max_fill_array2_safety_wit_4: "max_fill_array2_safety_wit_4"
  and proof_of_max_fill_array2_safety_wit_5: "max_fill_array2_safety_wit_5"
  and proof_of_max_fill_array2_safety_wit_6: "max_fill_array2_safety_wit_6"
  and proof_of_max_fill_array2_safety_wit_7: "max_fill_array2_safety_wit_7"
  and proof_of_max_fill_array2_safety_wit_8: "max_fill_array2_safety_wit_8"
  and proof_of_max_fill_array2_safety_wit_9: "max_fill_array2_safety_wit_9"
  and proof_of_max_fill_array2_safety_wit_10: "max_fill_array2_safety_wit_10"
  and proof_of_max_fill_array2_safety_wit_11: "max_fill_array2_safety_wit_11"
  and proof_of_max_fill_array2_safety_wit_12: "max_fill_array2_safety_wit_12"
  and proof_of_max_fill_array2_safety_wit_13: "max_fill_array2_safety_wit_13"
  and proof_of_max_fill_array2_safety_wit_14: "max_fill_array2_safety_wit_14"
  and proof_of_max_fill_array2_safety_wit_15: "max_fill_array2_safety_wit_15"
  and proof_of_max_fill_array2_safety_wit_16: "max_fill_array2_safety_wit_16"
  and proof_of_max_fill_array2_safety_wit_17: "max_fill_array2_safety_wit_17"
  and proof_of_max_fill_array2_safety_wit_18: "max_fill_array2_safety_wit_18"
  and proof_of_max_fill_array2_safety_wit_19: "max_fill_array2_safety_wit_19"
  and proof_of_max_fill_array2_entail_wit_1: "max_fill_array2_entail_wit_1"
  and proof_of_max_fill_array2_entail_wit_2: "max_fill_array2_entail_wit_2"
  and proof_of_max_fill_array2_entail_wit_3: "max_fill_array2_entail_wit_3"
  and proof_of_max_fill_array2_entail_wit_4_1: "max_fill_array2_entail_wit_4_1"
  and proof_of_max_fill_array2_entail_wit_4_2: "max_fill_array2_entail_wit_4_2"
  and proof_of_max_fill_array2_return_wit_1: "max_fill_array2_return_wit_1"
  and proof_of_max_fill_array2_partial_solve_wit_1: "max_fill_array2_partial_solve_wit_1"

end
