theory IntPtrArray2D_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_int_ptr_array2.int_ptr_array2_strategy_goal"
begin

named_theorems IntPtrArray2D_goal_vc_proofs "Primary VC proofs"

locale IntPtrArray2D_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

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
      (\<forall> i_id513::int. (\<forall> j::int. (((((0 <= i_id513) & (i_id513 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id513 rows default__List_Z) 0)) & ((Znth j (Znth i_id513 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''out'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> i_id516::int. (\<forall> j::int. (((((0 <= i_id516) & (i_id516 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id516 rows default__List_Z) 0)) & ((Znth j (Znth i_id516 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id519::int. (\<forall> c::int. (((((0 <= r_id519) & (r_id519 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id519 rows default__List_Z) 0)) & ((Znth c (Znth r_id519 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''sum'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id522::int. (\<forall> c::int. (((((0 <= r_id522) & (r_id522 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id522 rows default__List_Z) 0)) & ((Znth c (Znth r_id522 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      (sum = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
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
      (\<forall> r_id525::int. (\<forall> c::int. (((((0 <= r_id525) & (r_id525 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id525 rows default__List_Z) 0)) & ((Znth c (Znth r_id525 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id528::int. (\<forall> c::int. (((((0 <= r_id528) & (r_id528 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id528 rows default__List_Z) 0)) & ((Znth c (Znth r_id528 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id531::int. (\<forall> c::int. (((((0 <= r_id531) & (r_id531 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id531 rows default__List_Z) 0)) & ((Znth c (Znth r_id531 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id533::int. (((0 <= r_id533) & (r_id533 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id533 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id534::int. (\<forall> c_id535::int. (((((0 <= r_id534) & (r_id534 < grid_rows)) & (0 <= c_id535)) & (c_id535 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id535 (Znth r_id534 rows default__List_Z) 0)) & ((Znth c_id535 (Znth r_id534 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id537::int. (\<forall> c::int. (((((0 <= r_id537) & (r_id537 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id537 rows default__List_Z) 0)) & ((Znth c (Znth r_id537 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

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
      (\<forall> r_id540::int. (\<forall> c::int. (((((0 <= r_id540) & (r_id540 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id540 rows default__List_Z) 0)) & ((Znth c (Znth r_id540 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((INT_MIN) <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))\<rceil>\<^sub>p))))"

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
      (\<forall> r_id543::int. (\<forall> c::int. (((((0 <= r_id543) & (r_id543 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id543 rows default__List_Z) 0)) & ((Znth c (Znth r_id543 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id546::int. (\<forall> c::int. (((((0 <= r_id546) & (r_id546 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id546 rows default__List_Z) 0)) & ((Znth c (Znth r_id546 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id548::int. (((0 <= r_id548) & (r_id548 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id548 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id549::int. (\<forall> c_id550::int. (((((0 <= r_id549) & (r_id549 < grid_rows)) & (0 <= c_id550)) & (c_id550 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id550 (Znth r_id549 rows default__List_Z) 0)) & ((Znth c_id550 (Znth r_id549 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id552::int. (\<forall> c::int. (((((0 <= r_id552) & (r_id552 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id552 rows default__List_Z) 0)) & ((Znth c (Znth r_id552 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id555::int. (\<forall> c::int. (((((0 <= r_id555) & (r_id555 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id555 rows default__List_Z) 0)) & ((Znth c (Znth r_id555 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id558::int. (\<forall> c::int. (((((0 <= r_id558) & (r_id558 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id558 rows default__List_Z) 0)) & ((Znth c (Znth r_id558 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id560::int. (((0 <= r_id560) & (r_id560 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id560 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id561::int. (\<forall> c_id562::int. (((((0 <= r_id561) & (r_id561 < grid_rows)) & (0 <= c_id562)) & (c_id562 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id562 (Znth r_id561 rows default__List_Z) 0)) & ((Znth c_id562 (Znth r_id561 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id564::int. (\<forall> c::int. (((((0 <= r_id564) & (r_id564 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id564 rows default__List_Z) 0)) & ((Znth c (Znth r_id564 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id567::int. (\<forall> c::int. (((((0 <= r_id567) & (r_id567 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id567 rows default__List_Z) 0)) & ((Znth c (Znth r_id567 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id570::int. (\<forall> c::int. (((((0 <= r_id570) & (r_id570 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id570 rows default__List_Z) 0)) & ((Znth c (Znth r_id570 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id573::int. (\<forall> c::int. (((((0 <= r_id573) & (r_id573 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id573 rows default__List_Z) 0)) & ((Znth c (Znth r_id573 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id576::int. (\<forall> c::int. (((((0 <= r_id576) & (r_id576 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id576 rows default__List_Z) 0)) & ((Znth c (Znth r_id576 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id579::int. (\<forall> c::int. (((((0 <= r_id579) & (r_id579 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id579 rows default__List_Z) 0)) & ((Znth c (Znth r_id579 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id582::int. (\<forall> c::int. (((((0 <= r_id582) & (r_id582 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id582 rows default__List_Z) 0)) & ((Znth c (Znth r_id582 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> (out + (((sum - 1) \<div> capacity) + 1)))
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id585::int. (\<forall> c::int. (((((0 <= r_id585) & (r_id585 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id585 rows default__List_Z) 0)) & ((Znth c (Znth r_id585 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> (out + (((sum - 1) \<div> capacity) + 1)))
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id588::int. (\<forall> c::int. (((((0 <= r_id588) & (r_id588 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id588 rows default__List_Z) 0)) & ((Znth c (Znth r_id588 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id591::int. (\<forall> c::int. (((((0 <= r_id591) & (r_id591 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id591 rows default__List_Z) 0)) & ((Znth c (Znth r_id591 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> i_id594::int. (\<forall> j::int. (((((0 <= i_id594) & (i_id594 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id594 rows default__List_Z) 0)) & ((Znth j (Znth i_id594 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id597::int. (\<forall> c::int. (((((0 <= r_id597) & (r_id597 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id597 rows default__List_Z) 0)) & ((Znth c (Znth r_id597 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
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
      (\<forall> r_id601::int. (\<forall> c::int. (((((0 <= r_id601) & (r_id601 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id601 rows default__List_Z) 0)) & ((Znth c (Znth r_id601 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id603::int. (((0 <= r_id603) & (r_id603 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id603 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id604::int. (\<forall> c_id605::int. (((((0 <= r_id604) & (r_id604 < grid_rows)) & (0 <= c_id605)) & (c_id605 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id605 (Znth r_id604 rows default__List_Z) 0)) & ((Znth c_id605 (Znth r_id604 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (grid::int) (grid_rows::int) (grid_cols::int) (capacity::int) (i::int) (out::int) (row_ptr_id599::int) default__List_Z.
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
      (\<forall> r_id606::int. (((0 <= r_id606) & (r_id606 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id606 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id607::int. (\<forall> c_id608::int. (((((0 <= r_id607) & (r_id607 < grid_rows)) & (0 <= c_id608)) & (c_id608 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id608 (Znth r_id607 rows default__List_Z) 0)) & ((Znth c_id608 (Znth r_id607 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr_id599 (Zlength (Znth i rows default__List_Z)) (Znth i rows default__List_Z))
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr_id599 rows)) |-- (  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr_id599 rows)
  ** (IntArray.full row_ptr_id599 (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list))))))))"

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
      (\<forall> r_id610::int. (\<forall> c::int. (((((0 <= r_id610) & (r_id610 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id610 rows default__List_Z) 0)) & ((Znth c (Znth r_id610 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id613::int. (\<forall> c::int. (((((0 <= r_id613) & (r_id613 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id613 rows default__List_Z) 0)) & ((Znth c (Znth r_id613 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id616::int. (\<forall> c::int. (((((0 <= r_id616) & (r_id616 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id616 rows default__List_Z) 0)) & ((Znth c (Znth r_id616 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      (sum = 0) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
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
  \<lceil>(\<forall> r_id618::int. (((0 <= r_id618) & (r_id618 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id618 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id619::int. (\<forall> c_id620::int. (((((0 <= r_id619) & (r_id619 < grid_rows)) & (0 <= c_id620)) & (c_id620 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id620 (Znth r_id619 rows default__List_Z) 0)) & ((Znth c_id620 (Znth r_id619 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr_2 rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr_2)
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
      (\<forall> r_id622::int. (\<forall> c::int. (((((0 <= r_id622) & (r_id622 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id622 rows default__List_Z) 0)) & ((Znth c (Znth r_id622 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntArray.full row_ptr (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  EX row_ptr_2::int.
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
  \<lceil>(\<forall> r_id624::int. (((0 <= r_id624) & (r_id624 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id624 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id625::int. (\<forall> c_id626::int. (((((0 <= r_id625) & (r_id625 < grid_rows)) & (0 <= c_id626)) & (c_id626 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id626 (Znth r_id625 rows default__List_Z) 0)) & ((Znth c_id626 (Znth r_id625 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)))\<rceil>\<^sub>p &&
  \<lceil>((sum + (Znth j (Znth i rows ([] :: int list) :: (int list)) 0)) <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  (IntPtrArray2.missing_i grid grid_rows i row_ptr_2 rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr_2)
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
      (\<forall> r_id627::int. (((0 <= r_id627) & (r_id627 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id627 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id628::int. (\<forall> c_id629::int. (((((0 <= r_id628) & (r_id628 < grid_rows)) & (0 <= c_id629)) & (c_id629 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id629 (Znth r_id628 rows default__List_Z) 0)) & ((Znth c_id629 (Znth r_id628 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id631::int. (\<forall> c::int. (((((0 <= r_id631) & (r_id631 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id631 rows default__List_Z) 0)) & ((Znth c (Znth r_id631 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id634::int. (\<forall> c::int. (((((0 <= r_id634) & (r_id634 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id634 rows default__List_Z) 0)) & ((Znth c (Znth r_id634 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id637::int. (\<forall> c::int. (((((0 <= r_id637) & (r_id637 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id637 rows default__List_Z) 0)) & ((Znth c (Znth r_id637 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id640::int. (\<forall> c::int. (((((0 <= r_id640) & (r_id640 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id640 rows default__List_Z) 0)) & ((Znth c (Znth r_id640 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id643::int. (\<forall> c::int. (((((0 <= r_id643) & (r_id643 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id643 rows default__List_Z) 0)) & ((Znth c (Znth r_id643 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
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
  \<lceil>(\<forall> r_id645::int. (((0 <= r_id645) & (r_id645 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id645 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id646::int. (\<forall> c_id647::int. (((((0 <= r_id646) & (r_id646 < grid_rows)) & (0 <= c_id647)) & (c_id647 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id647 (Znth r_id646 rows default__List_Z) 0)) & ((Znth c_id647 (Znth r_id646 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p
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
      (\<forall> r_id648::int. (((0 <= r_id648) & (r_id648 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id648 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id649::int. (\<forall> c_id650::int. (((((0 <= r_id649) & (r_id649 < grid_rows)) & (0 <= c_id650)) & (c_id650 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id650 (Znth r_id649 rows default__List_Z) 0)) & ((Znth c_id650 (Znth r_id649 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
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
      (\<forall> r_id652::int. (\<forall> c::int. (((((0 <= r_id652) & (r_id652 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id652 rows default__List_Z) 0)) & ((Znth c (Znth r_id652 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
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
      (\<forall> r_id655::int. (\<forall> c::int. (((((0 <= r_id655) & (r_id655 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id655 rows default__List_Z) 0)) & ((Znth c (Znth r_id655 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id657::int. (((0 <= r_id657) & (r_id657 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id657 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id658::int. (\<forall> c_id659::int. (((((0 <= r_id658) & (r_id658 < grid_rows)) & (0 <= c_id659)) & (c_id659 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id659 (Znth r_id658 rows default__List_Z) 0)) & ((Znth c_id659 (Znth r_id658 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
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
      (\<forall> r_id660::int. (((0 <= r_id660) & (r_id660 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id660 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id661::int. (\<forall> c_id662::int. (((((0 <= r_id661) & (r_id661 < grid_rows)) & (0 <= c_id662)) & (c_id662 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id662 (Znth r_id661 rows default__List_Z) 0)) & ((Znth c_id662 (Znth r_id661 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id664::int. (\<forall> c::int. (((((0 <= r_id664) & (r_id664 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id664 rows default__List_Z) 0)) & ((Znth c (Znth r_id664 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id667::int. (\<forall> c::int. (((((0 <= r_id667) & (r_id667 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id667 rows default__List_Z) 0)) & ((Znth c (Znth r_id667 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id670::int. (\<forall> c::int. (((((0 <= r_id670) & (r_id670 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id670 rows default__List_Z) 0)) & ((Znth c (Znth r_id670 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  (IntPtrArray2.full grid grid_rows rows)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id672::int. (((0 <= r_id672) & (r_id672 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id672 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id673::int. (\<forall> c_id674::int. (((((0 <= r_id673) & (r_id673 < grid_rows)) & (0 <= c_id674)) & (c_id674 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id674 (Znth r_id673 rows default__List_Z) 0)) & ((Znth c_id674 (Znth r_id673 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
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
      (\<forall> r_id675::int. (((0 <= r_id675) & (r_id675 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id675 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id676::int. (\<forall> c_id677::int. (((((0 <= r_id676) & (r_id676 < grid_rows)) & (0 <= c_id677)) & (c_id677 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id677 (Znth r_id676 rows default__List_Z) 0)) & ((Znth c_id677 (Znth r_id676 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id679::int. (\<forall> c::int. (((((0 <= r_id679) & (r_id679 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id679 rows default__List_Z) 0)) & ((Znth c (Znth r_id679 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id682::int. (\<forall> c::int. (((((0 <= r_id682) & (r_id682 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id682 rows default__List_Z) 0)) & ((Znth c (Znth r_id682 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id685::int. (\<forall> c::int. (((((0 <= r_id685) & (r_id685 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id685 rows default__List_Z) 0)) & ((Znth c (Znth r_id685 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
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
  \<lceil>(\<forall> r_id687::int. (((0 <= r_id687) & (r_id687 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id687 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id688::int. (\<forall> c_id689::int. (((((0 <= r_id688) & (r_id688 < grid_rows)) & (0 <= c_id689)) & (c_id689 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id689 (Znth r_id688 rows default__List_Z) 0)) & ((Znth c_id689 (Znth r_id688 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= j)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  ((row_ptr + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows ([] :: int list) :: (int list)) 0))
  ** (IntArray.missing_i row_ptr j (0::int) (Zlength (Znth i rows ([] :: int list) :: (int list))) (Znth i rows ([] :: int list) :: (int list)))
  ** (IntPtrArray2.missing_i grid grid_rows i row_ptr rows)
  ** ((grid + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Znth", "Zlength", "IntArray.full", "IntPtrArray2.missing_i", "IntPtrArray2.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + IntPtrArray2D_goal_Operations  + qcp_strategy_1: int_ptr_array2_strategy_goal.int_ptr_array2_Strategy_Correct 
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
