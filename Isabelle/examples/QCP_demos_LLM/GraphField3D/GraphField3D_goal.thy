theory GraphField3D_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_array3.array3_strategy_goal" "Strategy_array2.array2_strategy_goal" "GraphField3D_c_program"
begin

named_theorems GraphField3D_goal_vc_proofs "Primary VC proofs"

locale GraphField3D_goal_Operations = QCP32BE_Operations  + CEnv GraphField3D_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> GraphField3D_c_program.ProgramCEnv"

abbreviation touch_plane_safety_wit_1 :: "bool" where
  "touch_plane_safety_wit_1 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int).
      ((rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> plane)
  ** ((cenv_variable_address qcp_selected_env ''rows_count'') # INT |-> rows_count)
  ** ((cenv_variable_address qcp_selected_env ''cols_count'') # INT |-> cols_count)
  ** (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation touch_plane_safety_wit_2 :: "bool" where
  "touch_plane_safety_wit_2 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (i::int).
      ((0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> plane)
  ** ((cenv_variable_address qcp_selected_env ''rows_count'') # INT |-> rows_count)
  ** ((cenv_variable_address qcp_selected_env ''cols_count'') # INT |-> cols_count)
  ** (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation touch_plane_safety_wit_3 :: "bool" where
  "touch_plane_safety_wit_3 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (i::int).
      ((i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> plane)
  ** ((cenv_variable_address qcp_selected_env ''rows_count'') # INT |-> rows_count)
  ** ((cenv_variable_address qcp_selected_env ''cols_count'') # INT |-> cols_count)
  ** (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation touch_plane_safety_wit_4 :: "bool" where
  "touch_plane_safety_wit_4 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (j::int) (i::int).
      ((0 <= j) \<longrightarrow>
      (j <= 4) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 3) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> plane)
  ** ((cenv_variable_address qcp_selected_env ''rows_count'') # INT |-> rows_count)
  ** ((cenv_variable_address qcp_selected_env ''cols_count'') # INT |-> cols_count)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>(4 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 4)\<rceil>\<^sub>p))))"

abbreviation touch_plane_safety_wit_5 :: "bool" where
  "touch_plane_safety_wit_5 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (j::int) (i::int).
      ((j < 4) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 4) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 3) \<longrightarrow>
      ((  (IntArray2.full plane (3::int) (4::int) plane_rows)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> plane)
  ** ((cenv_variable_address qcp_selected_env ''rows_count'') # INT |-> rows_count)
  ** ((cenv_variable_address qcp_selected_env ''cols_count'') # INT |-> cols_count)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation touch_plane_safety_wit_6 :: "bool" where
  "touch_plane_safety_wit_6 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (j::int) (i::int).
      ((j < 4) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 4) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 3) \<longrightarrow>
      ((  (IntArray2.full plane (3::int) (4::int) plane_rows)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> plane)
  ** ((cenv_variable_address qcp_selected_env ''rows_count'') # INT |-> rows_count)
  ** ((cenv_variable_address qcp_selected_env ''cols_count'') # INT |-> cols_count)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation touch_plane_safety_wit_7 :: "bool" where
  "touch_plane_safety_wit_7 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (j::int) (i::int).
      ((j >= 4) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 4) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 3) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> plane)
  ** ((cenv_variable_address qcp_selected_env ''rows_count'') # INT |-> rows_count)
  ** ((cenv_variable_address qcp_selected_env ''cols_count'') # INT |-> cols_count)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation touch_plane_safety_wit_8 :: "bool" where
  "touch_plane_safety_wit_8 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (j::int) (i::int).
      ((j >= 4) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 4) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 3) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> plane)
  ** ((cenv_variable_address qcp_selected_env ''rows_count'') # INT |-> rows_count)
  ** ((cenv_variable_address qcp_selected_env ''cols_count'') # INT |-> cols_count)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation touch_plane_entail_wit_1 :: "bool" where
  "touch_plane_entail_wit_1 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int).
      ((rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      ((  (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(rows_count = 3)\<rceil>\<^sub>p &&
  \<lceil>(cols_count = 4)\<rceil>\<^sub>p &&
  \<lceil>((Zlength plane_rows) = 3)\<rceil>\<^sub>p
  &&  (IntArray2.full plane (3::int) (4::int) plane_rows)))))"

abbreviation touch_plane_entail_wit_2 :: "bool" where
  "touch_plane_entail_wit_2 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (i::int).
      ((i < 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      ((  (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 4)\<rceil>\<^sub>p &&
  \<lceil>(rows_count = 3)\<rceil>\<^sub>p &&
  \<lceil>(cols_count = 4)\<rceil>\<^sub>p &&
  \<lceil>((Zlength plane_rows) = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 3)\<rceil>\<^sub>p
  &&  (IntArray2.full plane (3::int) (4::int) plane_rows)))))"

abbreviation touch_plane_entail_wit_3 :: "bool" where
  "touch_plane_entail_wit_3 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (j::int) (i::int).
      ((j < 4) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 4) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 3) \<longrightarrow>
      ((  (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= 4)\<rceil>\<^sub>p &&
  \<lceil>(rows_count = 3)\<rceil>\<^sub>p &&
  \<lceil>(cols_count = 4)\<rceil>\<^sub>p &&
  \<lceil>((Zlength plane_rows) = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 3)\<rceil>\<^sub>p
  &&  (IntArray2.full plane (3::int) (4::int) plane_rows)))))"

abbreviation touch_plane_entail_wit_4 :: "bool" where
  "touch_plane_entail_wit_4 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (j::int) (i::int).
      ((j >= 4) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 4) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 3) \<longrightarrow>
      ((  (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(rows_count = 3)\<rceil>\<^sub>p &&
  \<lceil>(cols_count = 4)\<rceil>\<^sub>p &&
  \<lceil>((Zlength plane_rows) = 3)\<rceil>\<^sub>p
  &&  (IntArray2.full plane (3::int) (4::int) plane_rows)))))"

abbreviation touch_plane_return_wit_1 :: "bool" where
  "touch_plane_return_wit_1 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (i::int).
      ((i >= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 3) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      ((  (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  (IntArray2.full plane (3::int) (4::int) plane_rows)))))"

abbreviation touch_plane_partial_solve_wit_1 :: "bool" where
  "touch_plane_partial_solve_wit_1 \<equiv>
    (\<forall> (plane_rows::((int list) list)) (plane::int) (rows_count::int) (cols_count::int) (j::int) (i::int) default__List_Z.
      ((j < 4) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 4) \<longrightarrow>
      (rows_count = 3) \<longrightarrow>
      (cols_count = 4) \<longrightarrow>
      ((Zlength plane_rows) = 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 3) \<longrightarrow>
      ((  (IntArray2.full plane (3::int) (4::int) plane_rows)) |-- (  \<lceil>(j < 4)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= 4)\<rceil>\<^sub>p &&
  \<lceil>(rows_count = 3)\<rceil>\<^sub>p &&
  \<lceil>(cols_count = 4)\<rceil>\<^sub>p &&
  \<lceil>((Zlength plane_rows) = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 3)\<rceil>\<^sub>p
  &&  (((plane + (i * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))) + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j (Znth i plane_rows default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (plane + (i * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))) j (0::int) (4::int) (Znth i plane_rows default__List_Z))
  ** (IntArray2.missing_i plane i (0::int) (3::int) (4::int) plane_rows)))))"

abbreviation touch_graph_direct_safety_wit_1 :: "bool" where
  "touch_graph_direct_safety_wit_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int).
      (((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_2 :: "bool" where
  "touch_graph_direct_safety_wit_2 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (i::int).
      ((0 <= i) \<longrightarrow>
      (i <= 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_3 :: "bool" where
  "touch_graph_direct_safety_wit_3 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (i::int).
      ((i < 2) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_4 :: "bool" where
  "touch_graph_direct_safety_wit_4 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (j::int) (i::int).
      ((0 <= j) \<longrightarrow>
      (j <= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_5 :: "bool" where
  "touch_graph_direct_safety_wit_5 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (j::int) (i::int).
      ((j < 3) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_6 :: "bool" where
  "touch_graph_direct_safety_wit_6 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (k::int) (i::int) (j::int).
      ((0 <= k) \<longrightarrow>
      (k <= 4) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < 3) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(4 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 4)\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_7 :: "bool" where
  "touch_graph_direct_safety_wit_7 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (k::int) (i::int) (j::int).
      ((k < 4) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= 4) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < 3) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_8 :: "bool" where
  "touch_graph_direct_safety_wit_8 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (k::int) (i::int) (j::int).
      ((k < 4) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= 4) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < 3) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_9 :: "bool" where
  "touch_graph_direct_safety_wit_9 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (k::int) (i::int) (j::int).
      ((k >= 4) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= 4) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < 3) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_10 :: "bool" where
  "touch_graph_direct_safety_wit_10 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (k::int) (i::int) (j::int).
      ((k >= 4) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= 4) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < 3) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_11 :: "bool" where
  "touch_graph_direct_safety_wit_11 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (j::int) (i::int).
      ((j >= 3) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_safety_wit_12 :: "bool" where
  "touch_graph_direct_safety_wit_12 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (j::int) (i::int).
      ((j >= 3) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation touch_graph_direct_entail_wit_1 :: "bool" where
  "touch_graph_direct_entail_wit_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int).
      (((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cubes) = 2)\<rceil>\<^sub>p
  &&  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_direct_entail_wit_2 :: "bool" where
  "touch_graph_direct_entail_wit_2 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (i::int).
      ((i < 2) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 2)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cubes) = 2)\<rceil>\<^sub>p
  &&  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_direct_entail_wit_3 :: "bool" where
  "touch_graph_direct_entail_wit_3 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (j::int) (i::int).
      ((j < 3) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 4)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < 3)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cubes) = 2)\<rceil>\<^sub>p
  &&  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_direct_entail_wit_4 :: "bool" where
  "touch_graph_direct_entail_wit_4 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (k::int) (i::int) (j::int).
      ((k < 4) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= 4) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < 3) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= (k + 1))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) <= 4)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < 3)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cubes) = 2)\<rceil>\<^sub>p
  &&  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_direct_entail_wit_5 :: "bool" where
  "touch_graph_direct_entail_wit_5 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (k::int) (i::int) (j::int).
      ((k >= 4) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= 4) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < 3) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 2)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cubes) = 2)\<rceil>\<^sub>p
  &&  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_direct_entail_wit_6 :: "bool" where
  "touch_graph_direct_entail_wit_6 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (j::int) (i::int).
      ((j >= 3) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= 3) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= 2)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cubes) = 2)\<rceil>\<^sub>p
  &&  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_direct_return_wit_1 :: "bool" where
  "touch_graph_direct_return_wit_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (i::int).
      ((i >= 2) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_direct_partial_solve_wit_1 :: "bool" where
  "touch_graph_direct_partial_solve_wit_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (k::int) (i::int) (j::int) default__List_Z default__List__List_Z.
      ((k < 4) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= 4) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < 2) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < 3) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(k < 4)\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= 4)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < 2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < 3)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cubes) = 2)\<rceil>\<^sub>p
  &&  (((((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (i * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (j * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))) + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth k (Znth j (Znth i cubes default__List__List_Z) default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (i * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (j * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))) k (0::int) (4::int) (Znth j (Znth i cubes default__List__List_Z) default__List_Z))
  ** (IntArray2.missing_i ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (i * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) j (0::int) (3::int) (4::int) (Znth i cubes default__List__List_Z))
  ** (IntArray3.missing_i (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') i (0::int) (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_plane_safety_wit_1 :: "bool" where
  "touch_graph_plane_safety_wit_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (layer::int).
      ((0 <= layer) \<longrightarrow>
      (layer < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''plane'') # PTR |->_)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** ((cenv_variable_address qcp_selected_env ''layer'') # INT |-> layer)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation touch_graph_plane_safety_wit_2 :: "bool" where
  "touch_graph_plane_safety_wit_2 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (layer::int).
      ((0 <= layer) \<longrightarrow>
      (layer < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> (((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (layer * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (0 * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))))
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** ((cenv_variable_address qcp_selected_env ''layer'') # INT |-> layer)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation touch_graph_plane_safety_wit_3 :: "bool" where
  "touch_graph_plane_safety_wit_3 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (layer::int).
      ((0 <= layer) \<longrightarrow>
      (layer < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> (((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (layer * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (0 * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))))
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** ((cenv_variable_address qcp_selected_env ''layer'') # INT |-> layer)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(4 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 4)\<rceil>\<^sub>p))))"

abbreviation touch_graph_plane_return_wit_1 :: "bool" where
  "touch_graph_plane_return_wit_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (layer::int).
      ((0 <= layer) \<longrightarrow>
      (layer < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_plane_partial_solve_wit_1_pure :: "bool" where
  "touch_graph_plane_partial_solve_wit_1_pure \<equiv>
    (
(\<forall> (cubes::(((int list) list) list)) (box::int) (layer::int) default__List__List_Z.
      ((0 <= layer) \<longrightarrow>
      (layer < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> (((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (layer * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (0 * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))))
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** ((cenv_variable_address qcp_selected_env ''layer'') # INT |-> layer)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((Zlength (Znth layer cubes default__List__List_Z)) = 3)\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (cubes::(((int list) list) list)) (box::int) (layer::int) default__List__List_Z.
      ((layer <= INT_MAX) \<longrightarrow>
      (layer >= INT_MIN) \<longrightarrow>
      (0 <= layer) \<longrightarrow>
      (layer < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> (((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (layer * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (0 * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))))
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** ((cenv_variable_address qcp_selected_env ''layer'') # INT |-> layer)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((Zlength (Znth layer cubes default__List__List_Z)) = 3)\<rceil>\<^sub>p)))))"

abbreviation touch_graph_plane_partial_solve_wit_1_pure_split_goal_1 :: "bool" where
  "touch_graph_plane_partial_solve_wit_1_pure_split_goal_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (layer::int) default__List__List_Z.
      ((layer <= INT_MAX) \<longrightarrow>
      (layer >= INT_MIN) \<longrightarrow>
      (0 <= layer) \<longrightarrow>
      (layer < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''plane'') # PTR |-> (((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (layer * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (0 * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))))
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** ((cenv_variable_address qcp_selected_env ''layer'') # INT |-> layer)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((Zlength (Znth layer cubes default__List__List_Z)) = 3)\<rceil>\<^sub>p))))"

abbreviation touch_graph_plane_partial_solve_wit_1_aux :: "bool" where
  "touch_graph_plane_partial_solve_wit_1_aux \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) (layer::int) default__List__List_Z.
      ((0 <= layer) \<longrightarrow>
      (layer < 2) \<longrightarrow>
      ((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((3::int) = 3)\<rceil>\<^sub>p &&
  \<lceil>((4::int) = 4)\<rceil>\<^sub>p &&
  \<lceil>((Zlength (Znth layer cubes default__List__List_Z)) = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= layer)\<rceil>\<^sub>p &&
  \<lceil>(layer < 2)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cubes) = 2)\<rceil>\<^sub>p
  &&  (IntArray2.full (((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (layer * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (0 * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))) (3::int) (4::int) (Znth layer cubes default__List__List_Z))
  ** (IntArray3.missing_i (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') layer (0::int) (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_plane_partial_solve_wit_1 :: "bool" where
  "touch_graph_plane_partial_solve_wit_1 \<equiv>
    (touch_graph_plane_partial_solve_wit_1_pure) \<longrightarrow> (touch_graph_plane_partial_solve_wit_1_aux)"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "Zlength", "replace_Znth", "IntArray.full", "Znth", "IntArray.missing_i", "IntArray2.missing_i", "IntArray2.full", "IntArray3.missing_i", "IntArray3.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + GraphField3D_goal_Operations  + qcp_strategy_1: array3_strategy_goal.array3_Strategy_Correct  + qcp_strategy_2: array2_strategy_goal.array2_Strategy_Correct 
+
  assumes proof_of_touch_plane_safety_wit_1: "touch_plane_safety_wit_1"
  and proof_of_touch_plane_safety_wit_2: "touch_plane_safety_wit_2"
  and proof_of_touch_plane_safety_wit_3: "touch_plane_safety_wit_3"
  and proof_of_touch_plane_safety_wit_4: "touch_plane_safety_wit_4"
  and proof_of_touch_plane_safety_wit_5: "touch_plane_safety_wit_5"
  and proof_of_touch_plane_safety_wit_6: "touch_plane_safety_wit_6"
  and proof_of_touch_plane_safety_wit_7: "touch_plane_safety_wit_7"
  and proof_of_touch_plane_safety_wit_8: "touch_plane_safety_wit_8"
  and proof_of_touch_plane_entail_wit_1: "touch_plane_entail_wit_1"
  and proof_of_touch_plane_entail_wit_2: "touch_plane_entail_wit_2"
  and proof_of_touch_plane_entail_wit_3: "touch_plane_entail_wit_3"
  and proof_of_touch_plane_entail_wit_4: "touch_plane_entail_wit_4"
  and proof_of_touch_plane_return_wit_1: "touch_plane_return_wit_1"
  and proof_of_touch_plane_partial_solve_wit_1: "touch_plane_partial_solve_wit_1"
  and proof_of_touch_graph_direct_safety_wit_1: "touch_graph_direct_safety_wit_1"
  and proof_of_touch_graph_direct_safety_wit_2: "touch_graph_direct_safety_wit_2"
  and proof_of_touch_graph_direct_safety_wit_3: "touch_graph_direct_safety_wit_3"
  and proof_of_touch_graph_direct_safety_wit_4: "touch_graph_direct_safety_wit_4"
  and proof_of_touch_graph_direct_safety_wit_5: "touch_graph_direct_safety_wit_5"
  and proof_of_touch_graph_direct_safety_wit_6: "touch_graph_direct_safety_wit_6"
  and proof_of_touch_graph_direct_safety_wit_7: "touch_graph_direct_safety_wit_7"
  and proof_of_touch_graph_direct_safety_wit_8: "touch_graph_direct_safety_wit_8"
  and proof_of_touch_graph_direct_safety_wit_9: "touch_graph_direct_safety_wit_9"
  and proof_of_touch_graph_direct_safety_wit_10: "touch_graph_direct_safety_wit_10"
  and proof_of_touch_graph_direct_safety_wit_11: "touch_graph_direct_safety_wit_11"
  and proof_of_touch_graph_direct_safety_wit_12: "touch_graph_direct_safety_wit_12"
  and proof_of_touch_graph_direct_entail_wit_1: "touch_graph_direct_entail_wit_1"
  and proof_of_touch_graph_direct_entail_wit_2: "touch_graph_direct_entail_wit_2"
  and proof_of_touch_graph_direct_entail_wit_3: "touch_graph_direct_entail_wit_3"
  and proof_of_touch_graph_direct_entail_wit_4: "touch_graph_direct_entail_wit_4"
  and proof_of_touch_graph_direct_entail_wit_5: "touch_graph_direct_entail_wit_5"
  and proof_of_touch_graph_direct_entail_wit_6: "touch_graph_direct_entail_wit_6"
  and proof_of_touch_graph_direct_return_wit_1: "touch_graph_direct_return_wit_1"
  and proof_of_touch_graph_direct_partial_solve_wit_1: "touch_graph_direct_partial_solve_wit_1"
  and proof_of_touch_graph_plane_safety_wit_1: "touch_graph_plane_safety_wit_1"
  and proof_of_touch_graph_plane_safety_wit_2: "touch_graph_plane_safety_wit_2"
  and proof_of_touch_graph_plane_safety_wit_3: "touch_graph_plane_safety_wit_3"
  and proof_of_touch_graph_plane_return_wit_1: "touch_graph_plane_return_wit_1"
  and proof_of_touch_graph_plane_partial_solve_wit_1_pure: "touch_graph_plane_partial_solve_wit_1_pure"
  and proof_of_touch_graph_plane_partial_solve_wit_1: "touch_graph_plane_partial_solve_wit_1"

end
