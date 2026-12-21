theory IntArray2D_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_array2.array2_strategy_goal"
begin

named_theorems IntArray2D_goal_vc_proofs "Primary VC proofs"

locale IntArray2D_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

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
      (\<forall> i_id486::int. (\<forall> j::int. (((((0 <= i_id486) & (i_id486 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id486 rows default__List_Z) 0)) & ((Znth j (Znth i_id486 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''out'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> i_id489::int. (\<forall> j::int. (((((0 <= i_id489) & (i_id489 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id489 rows default__List_Z) 0)) & ((Znth j (Znth i_id489 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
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
      (\<forall> r_id492::int. (\<forall> c::int. (((((0 <= r_id492) & (r_id492 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id492 rows default__List_Z) 0)) & ((Znth c (Znth r_id492 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''sum'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id495::int. (\<forall> c::int. (((((0 <= r_id495) & (r_id495 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id495 rows default__List_Z) 0)) & ((Znth c (Znth r_id495 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id498::int. (\<forall> c::int. (((((0 <= r_id498) & (r_id498 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id498 rows default__List_Z) 0)) & ((Znth c (Znth r_id498 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id501::int. (\<forall> c::int. (((((0 <= r_id501) & (r_id501 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id501 rows default__List_Z) 0)) & ((Znth c (Znth r_id501 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id504::int. (\<forall> c::int. (((((0 <= r_id504) & (r_id504 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id504 rows default__List_Z) 0)) & ((Znth c (Znth r_id504 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)) |-- (  \<lceil>((sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id506::int. (((0 <= r_id506) & (r_id506 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id506 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id507::int. (\<forall> c_id508::int. (((((0 <= r_id507) & (r_id507 < grid_rows)) & (0 <= c_id508)) & (c_id508 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id508 (Znth r_id507 rows default__List_Z) 0)) & ((Znth c_id508 (Znth r_id507 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)) |-- (  \<lceil>((sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> r_id510::int. (\<forall> c::int. (((((0 <= r_id510) & (r_id510 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id510 rows default__List_Z) 0)) & ((Znth c (Znth r_id510 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)) |-- (  \<lceil>((sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)) <= INT_MAX)\<rceil>\<^sub>p))))"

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
      (\<forall> r_id513::int. (\<forall> c::int. (((((0 <= r_id513) & (r_id513 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id513 rows default__List_Z) 0)) & ((Znth c (Znth r_id513 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)) |-- (  \<lceil>((INT_MIN) <= (sum + (Znth j (Znth i rows default__List_Z) (0::int) :: int)))\<rceil>\<^sub>p))))"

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
      (\<forall> r_id516::int. (\<forall> c::int. (((((0 <= r_id516) & (r_id516 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id516 rows default__List_Z) 0)) & ((Znth c (Znth r_id516 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id519::int. (\<forall> c::int. (((((0 <= r_id519) & (r_id519 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id519 rows default__List_Z) 0)) & ((Znth c (Znth r_id519 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id522::int. (\<forall> c::int. (((((0 <= r_id522) & (r_id522 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id522 rows default__List_Z) 0)) & ((Znth c (Znth r_id522 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id524::int. (((0 <= r_id524) & (r_id524 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id524 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id525::int. (\<forall> c_id526::int. (((((0 <= r_id525) & (r_id525 < grid_rows)) & (0 <= c_id526)) & (c_id526 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id526 (Znth r_id525 rows default__List_Z) 0)) & ((Znth c_id526 (Znth r_id525 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id528::int. (\<forall> c::int. (((((0 <= r_id528) & (r_id528 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id528 rows default__List_Z) 0)) & ((Znth c (Znth r_id528 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id531::int. (\<forall> c::int. (((((0 <= r_id531) & (r_id531 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id531 rows default__List_Z) 0)) & ((Znth c (Znth r_id531 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id534::int. (\<forall> c::int. (((((0 <= r_id534) & (r_id534 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id534 rows default__List_Z) 0)) & ((Znth c (Znth r_id534 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id536::int. (((0 <= r_id536) & (r_id536 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id536 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id537::int. (\<forall> c_id538::int. (((((0 <= r_id537) & (r_id537 < grid_rows)) & (0 <= c_id538)) & (c_id538 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id538 (Znth r_id537 rows default__List_Z) 0)) & ((Znth c_id538 (Znth r_id537 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id540::int. (\<forall> c::int. (((((0 <= r_id540) & (r_id540 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id540 rows default__List_Z) 0)) & ((Znth c (Znth r_id540 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id543::int. (\<forall> c::int. (((((0 <= r_id543) & (r_id543 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id543 rows default__List_Z) 0)) & ((Znth c (Znth r_id543 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id546::int. (\<forall> c::int. (((((0 <= r_id546) & (r_id546 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id546 rows default__List_Z) 0)) & ((Znth c (Znth r_id546 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id549::int. (\<forall> c::int. (((((0 <= r_id549) & (r_id549 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id549 rows default__List_Z) 0)) & ((Znth c (Znth r_id549 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id552::int. (\<forall> c::int. (((((0 <= r_id552) & (r_id552 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id552 rows default__List_Z) 0)) & ((Znth c (Znth r_id552 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id555::int. (\<forall> c::int. (((((0 <= r_id555) & (r_id555 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id555 rows default__List_Z) 0)) & ((Znth c (Znth r_id555 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''sum'') # INT |-> sum)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id558::int. (\<forall> c::int. (((((0 <= r_id558) & (r_id558 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id558 rows default__List_Z) 0)) & ((Znth c (Znth r_id558 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> (out + (((sum - 1) \<div> capacity) + 1)))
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
      (\<forall> r_id561::int. (\<forall> c::int. (((((0 <= r_id561) & (r_id561 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id561 rows default__List_Z) 0)) & ((Znth c (Znth r_id561 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> (out + (((sum - 1) \<div> capacity) + 1)))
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
      (\<forall> r_id564::int. (\<forall> c::int. (((((0 <= r_id564) & (r_id564 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id564 rows default__List_Z) 0)) & ((Znth c (Znth r_id564 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> r_id567::int. (\<forall> c::int. (((((0 <= r_id567) & (r_id567 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id567 rows default__List_Z) 0)) & ((Znth c (Znth r_id567 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''grid_rows'') # INT |-> grid_rows)
  ** ((cenv_variable_address qcp_selected_env ''grid_cols'') # INT |-> grid_cols)
  ** ((cenv_variable_address qcp_selected_env ''grid'') # PTR |-> grid)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''out'') # INT |-> out)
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
      (\<forall> i_id570::int. (\<forall> j::int. (((((0 <= i_id570) & (i_id570 < grid_rows)) & (0 <= j)) & (j < grid_cols)) \<longrightarrow> ((0 <= (Znth j (Znth i_id570 rows default__List_Z) 0)) & ((Znth j (Znth i_id570 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id573::int. (\<forall> c::int. (((((0 <= r_id573) & (r_id573 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id573 rows default__List_Z) 0)) & ((Znth c (Znth r_id573 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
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
      (\<forall> r_id576::int. (\<forall> c::int. (((((0 <= r_id576) & (r_id576 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id576 rows default__List_Z) 0)) & ((Znth c (Znth r_id576 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id578::int. (((0 <= r_id578) & (r_id578 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id578 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id579::int. (\<forall> c_id580::int. (((((0 <= r_id579) & (r_id579 < grid_rows)) & (0 <= c_id580)) & (c_id580 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id580 (Znth r_id579 rows default__List_Z) 0)) & ((Znth c_id580 (Znth r_id579 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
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
      (\<forall> r_id581::int. (((0 <= r_id581) & (r_id581 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id581 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id582::int. (\<forall> c_id583::int. (((((0 <= r_id582) & (r_id582 < grid_rows)) & (0 <= c_id583)) & (c_id583 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id583 (Znth r_id582 rows default__List_Z) 0)) & ((Znth c_id583 (Znth r_id582 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id585::int. (\<forall> c::int. (((((0 <= r_id585) & (r_id585 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id585 rows default__List_Z) 0)) & ((Znth c (Znth r_id585 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id588::int. (\<forall> c::int. (((((0 <= r_id588) & (r_id588 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id588 rows default__List_Z) 0)) & ((Znth c (Znth r_id588 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)) |-- (  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(grid_rows <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(grid_cols <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 10)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id590::int. (((0 <= r_id590) & (r_id590 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id590 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id591::int. (\<forall> c_id592::int. (((((0 <= r_id591) & (r_id591 < grid_rows)) & (0 <= c_id592)) & (c_id592 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id592 (Znth r_id591 rows default__List_Z) 0)) & ((Znth c_id592 (Znth r_id591 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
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
      (\<forall> r_id593::int. (((0 <= r_id593) & (r_id593 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id593 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id594::int. (\<forall> c_id595::int. (((((0 <= r_id594) & (r_id594 < grid_rows)) & (0 <= c_id595)) & (c_id595 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id595 (Znth r_id594 rows default__List_Z) 0)) & ((Znth c_id595 (Znth r_id594 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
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
      (\<forall> r_id597::int. (\<forall> c::int. (((((0 <= r_id597) & (r_id597 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id597 rows default__List_Z) 0)) & ((Znth c (Znth r_id597 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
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
      (\<forall> r_id600::int. (\<forall> c::int. (((((0 <= r_id600) & (r_id600 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id600 rows default__List_Z) 0)) & ((Znth c (Znth r_id600 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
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
      (\<forall> r_id603::int. (\<forall> c::int. (((((0 <= r_id603) & (r_id603 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id603 rows default__List_Z) 0)) & ((Znth c (Znth r_id603 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
      ((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < grid_rows) \<longrightarrow>
      (0 <= sum) \<longrightarrow>
      (sum <= j) \<longrightarrow>
      (0 <= out) \<longrightarrow>
      (out <= (i * grid_cols)) \<longrightarrow>
      ((  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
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
      (\<forall> r_id606::int. (\<forall> c::int. (((((0 <= r_id606) & (r_id606 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id606 rows default__List_Z) 0)) & ((Znth c (Znth r_id606 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id608::int. (((0 <= r_id608) & (r_id608 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id608 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id609::int. (\<forall> c_id610::int. (((((0 <= r_id609) & (r_id609 < grid_rows)) & (0 <= c_id610)) & (c_id610 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id610 (Znth r_id609 rows default__List_Z) 0)) & ((Znth c_id610 (Znth r_id609 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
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
      (\<forall> r_id611::int. (((0 <= r_id611) & (r_id611 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id611 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id612::int. (\<forall> c_id613::int. (((((0 <= r_id612) & (r_id612 < grid_rows)) & (0 <= c_id613)) & (c_id613 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id613 (Znth r_id612 rows default__List_Z) 0)) & ((Znth c_id613 (Znth r_id612 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id615::int. (\<forall> c::int. (((((0 <= r_id615) & (r_id615 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id615 rows default__List_Z) 0)) & ((Znth c (Znth r_id615 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id618::int. (\<forall> c::int. (((((0 <= r_id618) & (r_id618 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id618 rows default__List_Z) 0)) & ((Znth c (Znth r_id618 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id621::int. (\<forall> c::int. (((((0 <= r_id621) & (r_id621 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id621 rows default__List_Z) 0)) & ((Znth c (Znth r_id621 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id623::int. (((0 <= r_id623) & (r_id623 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id623 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id624::int. (\<forall> c_id625::int. (((((0 <= r_id624) & (r_id624 < grid_rows)) & (0 <= c_id625)) & (c_id625 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id625 (Znth r_id624 rows default__List_Z) 0)) & ((Znth c_id625 (Znth r_id624 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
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
      (\<forall> r_id626::int. (((0 <= r_id626) & (r_id626 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id626 rows default__List_Z)) = grid_cols))) \<longrightarrow>
      (\<forall> r_id627::int. (\<forall> c_id628::int. (((((0 <= r_id627) & (r_id627 < grid_rows)) & (0 <= c_id628)) & (c_id628 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id628 (Znth r_id627 rows default__List_Z) 0)) & ((Znth c_id628 (Znth r_id627 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id630::int. (\<forall> c::int. (((((0 <= r_id630) & (r_id630 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id630 rows default__List_Z) 0)) & ((Znth c (Znth r_id630 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id633::int. (\<forall> c::int. (((((0 <= r_id633) & (r_id633 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id633 rows default__List_Z) 0)) & ((Znth c (Znth r_id633 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
      (\<forall> r_id636::int. (\<forall> c::int. (((((0 <= r_id636) & (r_id636 < grid_rows)) & (0 <= c)) & (c < grid_cols)) \<longrightarrow> ((0 <= (Znth c (Znth r_id636 rows default__List_Z) 0)) & ((Znth c (Znth r_id636 rows default__List_Z) 0) <= 1))))) \<longrightarrow>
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
  \<lceil>(\<forall> r_id638::int. (((0 <= r_id638) & (r_id638 < grid_rows)) \<longrightarrow> ((Zlength (Znth r_id638 rows default__List_Z)) = grid_cols)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id639::int. (\<forall> c_id640::int. (((((0 <= r_id639) & (r_id639 < grid_rows)) & (0 <= c_id640)) & (c_id640 < grid_cols)) \<longrightarrow> ((0 <= (Znth c_id640 (Znth r_id639 rows default__List_Z) 0)) & ((Znth c_id640 (Znth r_id639 rows default__List_Z) 0) <= 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth i rows ([] :: int list) :: (int list))) = grid_cols)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < grid_rows)\<rceil>\<^sub>p &&
  \<lceil>(0 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= j)\<rceil>\<^sub>p &&
  \<lceil>(0 <= out)\<rceil>\<^sub>p &&
  \<lceil>(out <= (i * grid_cols))\<rceil>\<^sub>p
  &&  ((grid + (((i * grid_cols) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (grid + ((i * grid_cols) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) j (0::int) grid_cols (Znth i rows default__List_Z))
  ** (IntArray2.missing_i grid i (0::int) grid_rows grid_cols rows)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "Zlength", "replace_Znth", "IntArray.full", "Znth", "IntArray.missing_i", "IntArray2.missing_i", "IntArray2.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + IntArray2D_goal_Operations  + qcp_strategy_1: array2_strategy_goal.array2_Strategy_Correct 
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
