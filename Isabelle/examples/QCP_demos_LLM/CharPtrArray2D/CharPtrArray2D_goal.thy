theory CharPtrArray2D_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_ptr_array2.ptr_array2_strategy_goal"
begin

named_theorems CharPtrArray2D_goal_vc_proofs "Primary VC proofs"

locale CharPtrArray2D_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation check_dict_case_safety_wit_1 :: "bool" where
  "check_dict_case_safety_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id537::int. (\<forall> i::int. (((((0 <= k_id537) & (k_id537 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id537 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id537 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''isupper'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_2 :: "bool" where
  "check_dict_case_safety_wit_2 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id540::int. (\<forall> i::int. (((((0 <= k_id540) & (k_id540 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id540 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id540 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''islower'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_3 :: "bool" where
  "check_dict_case_safety_wit_3 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id543::int. (\<forall> i::int. (((((0 <= k_id543) & (k_id543 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id543 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id543 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_4 :: "bool" where
  "check_dict_case_safety_wit_4 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((dict_size = 0) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id546::int. (\<forall> i::int. (((((0 <= k_id546) & (k_id546 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id546 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id546 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_5 :: "bool" where
  "check_dict_case_safety_wit_5 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((dict_size ~= 0) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id549::int. (\<forall> i::int. (((((0 <= k_id549) & (k_id549 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id549 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id549 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_6 :: "bool" where
  "check_dict_case_safety_wit_6 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id552::int. (\<forall> i::int. (((((0 <= r_id552) & (r_id552 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id552 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id552 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_7 :: "bool" where
  "check_dict_case_safety_wit_7 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      ((0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id555::int. (\<forall> i0::int. (((((0 <= r_id555) & (r_id555 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id555 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id555 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_8 :: "bool" where
  "check_dict_case_safety_wit_8 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id558::int. (\<forall> i0::int. (((((0 <= r_id558) & (r_id558 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id558 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id558 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(65 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 65)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_9 :: "bool" where
  "check_dict_case_safety_wit_9 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id561::int. (\<forall> i0::int. (((((0 <= r_id561) & (r_id561 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id561 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id561 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(90 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 90)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_10 :: "bool" where
  "check_dict_case_safety_wit_10 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id564::int. (\<forall> i0::int. (((((0 <= r_id564) & (r_id564 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id564 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id564 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_11 :: "bool" where
  "check_dict_case_safety_wit_11 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id567::int. (\<forall> i0::int. (((((0 <= r_id567) & (r_id567 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id567 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id567 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(122 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 122)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_12 :: "bool" where
  "check_dict_case_safety_wit_12 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id570::int. (\<forall> i0::int. (((((0 <= r_id570) & (r_id570 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id570 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id570 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(122 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 122)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_13 :: "bool" where
  "check_dict_case_safety_wit_13 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id573::int. (\<forall> i0::int. (((((0 <= r_id573) & (r_id573 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id573 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id573 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_14 :: "bool" where
  "check_dict_case_safety_wit_14 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id576::int. (\<forall> i0::int. (((((0 <= r_id576) & (r_id576 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id576 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id576 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_15 :: "bool" where
  "check_dict_case_safety_wit_15 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id579::int. (\<forall> i0::int. (((((0 <= r_id579) & (r_id579 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id579 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id579 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_16 :: "bool" where
  "check_dict_case_safety_wit_16 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id582::int. (\<forall> i0::int. (((((0 <= r_id582) & (r_id582 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id582 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id582 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_17 :: "bool" where
  "check_dict_case_safety_wit_17 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id585::int. (\<forall> i0::int. (((((0 <= r_id585) & (r_id585 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id585 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id585 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(65 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 65)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_18 :: "bool" where
  "check_dict_case_safety_wit_18 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id588::int. (\<forall> i0::int. (((((0 <= r_id588) & (r_id588 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id588 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id588 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(65 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 65)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_19 :: "bool" where
  "check_dict_case_safety_wit_19 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id591::int. (\<forall> i0::int. (((((0 <= r_id591) & (r_id591 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id591 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id591 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_20 :: "bool" where
  "check_dict_case_safety_wit_20 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id594::int. (\<forall> i0::int. (((((0 <= r_id594) & (r_id594 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id594 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id594 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_21 :: "bool" where
  "check_dict_case_safety_wit_21 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id597::int. (\<forall> i0::int. (((((0 <= r_id597) & (r_id597 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id597 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id597 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(90 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 90)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_22 :: "bool" where
  "check_dict_case_safety_wit_22 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id600::int. (\<forall> i0::int. (((((0 <= r_id600) & (r_id600 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id600 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id600 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(90 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 90)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_23 :: "bool" where
  "check_dict_case_safety_wit_23 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id603::int. (\<forall> i0::int. (((((0 <= r_id603) & (r_id603 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id603 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id603 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_24 :: "bool" where
  "check_dict_case_safety_wit_24 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id606::int. (\<forall> i0::int. (((((0 <= r_id606) & (r_id606 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id606 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id606 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_25 :: "bool" where
  "check_dict_case_safety_wit_25 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id609::int. (\<forall> i0::int. (((((0 <= r_id609) & (r_id609 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id609 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id609 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_26 :: "bool" where
  "check_dict_case_safety_wit_26 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id612::int. (\<forall> i0::int. (((((0 <= r_id612) & (r_id612 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id612 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id612 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_27 :: "bool" where
  "check_dict_case_safety_wit_27 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id615::int. (\<forall> i0::int. (((((0 <= r_id615) & (r_id615 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id615 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id615 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_28 :: "bool" where
  "check_dict_case_safety_wit_28 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id618::int. (\<forall> i0::int. (((((0 <= r_id618) & (r_id618 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id618 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id618 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_29 :: "bool" where
  "check_dict_case_safety_wit_29 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id621::int. (\<forall> i0::int. (((((0 <= r_id621) & (r_id621 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id621 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id621 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_30 :: "bool" where
  "check_dict_case_safety_wit_30 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id624::int. (\<forall> i0::int. (((((0 <= r_id624) & (r_id624 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id624 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id624 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(122 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 122)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_31 :: "bool" where
  "check_dict_case_safety_wit_31 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id627::int. (\<forall> i0::int. (((((0 <= r_id627) & (r_id627 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id627 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id627 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_32 :: "bool" where
  "check_dict_case_safety_wit_32 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id630::int. (\<forall> i0::int. (((((0 <= r_id630) & (r_id630 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id630 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id630 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_33 :: "bool" where
  "check_dict_case_safety_wit_33 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id633::int. (\<forall> i0::int. (((((0 <= r_id633) & (r_id633 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id633 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id633 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((1 + islower) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (1 + islower))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_34 :: "bool" where
  "check_dict_case_safety_wit_34 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id636::int. (\<forall> i0::int. (((((0 <= r_id636) & (r_id636 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id636 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id636 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((isupper + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (isupper + 1))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_35 :: "bool" where
  "check_dict_case_safety_wit_35 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id639::int. (\<forall> i0::int. (((((0 <= r_id639) & (r_id639 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id639 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id639 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_36 :: "bool" where
  "check_dict_case_safety_wit_36 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id642::int. (\<forall> i0::int. (((((0 <= r_id642) & (r_id642 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id642 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id642 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_37 :: "bool" where
  "check_dict_case_safety_wit_37 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id645::int. (\<forall> i0::int. (((((0 <= r_id645) & (r_id645 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id645 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id645 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_38 :: "bool" where
  "check_dict_case_safety_wit_38 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id648::int. (\<forall> i0::int. (((((0 <= r_id648) & (r_id648 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id648 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id648 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_39 :: "bool" where
  "check_dict_case_safety_wit_39 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id651::int. (\<forall> i0::int. (((((0 <= r_id651) & (r_id651 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id651 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id651 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id653::int. (((0 <= r_id653) & (r_id653 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id653 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id653 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id653 rows ([] :: int list) :: (int list))) - 1) (Znth r_id653 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id654::int. (\<forall> i0_id655::int. (((((0 <= r_id654) & (r_id654 < dict_size)) & (0 <= i0_id655)) & (i0_id655 < ((Zlength (Znth r_id654 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id655 (Znth r_id654 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p)))))"

abbreviation check_dict_case_safety_wit_39_split_goal_1 :: "bool" where
  "check_dict_case_safety_wit_39_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id657::int. (\<forall> i0::int. (((((0 <= r_id657) & (r_id657 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id657 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id657 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_39_split_goal_2 :: "bool" where
  "check_dict_case_safety_wit_39_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id660::int. (\<forall> i0::int. (((((0 <= r_id660) & (r_id660 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id660 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id660 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_40 :: "bool" where
  "check_dict_case_safety_wit_40 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id663::int. (\<forall> i0::int. (((((0 <= r_id663) & (r_id663 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id663 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id663 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_41 :: "bool" where
  "check_dict_case_safety_wit_41 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id666::int. (\<forall> i0::int. (((((0 <= r_id666) & (r_id666 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id666 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id666 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id668::int. (((0 <= r_id668) & (r_id668 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id668 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id668 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id668 rows ([] :: int list) :: (int list))) - 1) (Znth r_id668 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id669::int. (\<forall> i0_id670::int. (((((0 <= r_id669) & (r_id669 < dict_size)) & (0 <= i0_id670)) & (i0_id670 < ((Zlength (Znth r_id669 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id670 (Znth r_id669 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p)))))"

abbreviation check_dict_case_safety_wit_41_split_goal_1 :: "bool" where
  "check_dict_case_safety_wit_41_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id672::int. (\<forall> i0::int. (((((0 <= r_id672) & (r_id672 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id672 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id672 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_41_split_goal_2 :: "bool" where
  "check_dict_case_safety_wit_41_split_goal_2 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id675::int. (\<forall> i0::int. (((((0 <= r_id675) & (r_id675 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id675 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id675 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_42 :: "bool" where
  "check_dict_case_safety_wit_42 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id678::int. (\<forall> i0::int. (((((0 <= r_id678) & (r_id678 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id678 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id678 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''key'') # PTR |-> row_ptr)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> 1)
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_43 :: "bool" where
  "check_dict_case_safety_wit_43 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id681::int. (\<forall> i0::int. (((((0 <= r_id681) & (r_id681 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id681 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id681 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_44 :: "bool" where
  "check_dict_case_safety_wit_44 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id684::int. (\<forall> i0::int. (((((0 <= r_id684) & (r_id684 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id684 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id684 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_safety_wit_45 :: "bool" where
  "check_dict_case_safety_wit_45 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((k >= dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id687::int. (\<forall> i::int. (((((0 <= r_id687) & (r_id687 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id687 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id687 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dict_size'') # INT |-> dict_size)
  ** ((cenv_variable_address qcp_selected_env ''keys'') # PTR |-> keys)
  ** ((cenv_variable_address qcp_selected_env ''islower'') # INT |-> islower)
  ** ((cenv_variable_address qcp_selected_env ''isupper'') # INT |-> isupper)
  ** (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation check_dict_case_entail_wit_1 :: "bool" where
  "check_dict_case_entail_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((dict_size ~= 0) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id690::int. (\<forall> i::int. (((((0 <= k_id690) & (k_id690 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id690 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id690 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id693::int. (\<forall> i_id694::int. (((((0 <= r_id693) & (r_id693 < dict_size)) & (0 <= i_id694)) & (i_id694 < ((Zlength (Znth r_id693 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id694 (Znth r_id693 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_entail_wit_2 :: "bool" where
  "check_dict_case_entail_wit_2 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((k < dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id697::int. (\<forall> i::int. (((((0 <= r_id697) & (r_id697 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id697 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id697 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  EX row_ptr::int.
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id699::int. (((0 <= r_id699) & (r_id699 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id699 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id699 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id699 rows ([] :: int list) :: (int list))) - 1) (Znth r_id699 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id700::int. (\<forall> i_id701::int. (((((0 <= r_id700) & (r_id700 < dict_size)) & (0 <= i_id701)) & (i_id701 < ((Zlength (Znth r_id700 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id701 (Znth r_id700 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size::int) (k::int) (islower::int) (isupper::int) (row_ptr_id695::int) default__List_Z.
      ((k < dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id702::int. (((0 <= r_id702) & (r_id702 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id702 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id702 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id702 rows ([] :: int list) :: (int list))) - 1) (Znth r_id702 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id703::int. (\<forall> i_id704::int. (((((0 <= r_id703) & (r_id703 < dict_size)) & (0 <= i_id704)) & (i_id704 < ((Zlength (Znth r_id703 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id704 (Znth r_id703 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr_id695 (Zlength (Znth k rows default__List_Z)) (Znth k rows default__List_Z))) |-- (  (CharArray.full row_ptr_id695 (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list))))))))"

abbreviation check_dict_case_entail_wit_2_split_goal_spatial :: "bool" where
  "check_dict_case_entail_wit_2_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (dict_size::int) (k::int) (islower::int) (isupper::int) (row_ptr::int) default__List_Z.
      ((k < dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id706::int. (\<forall> i::int. (((((0 <= r_id706) & (r_id706 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id706 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id706 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows default__List_Z)) (Znth k rows default__List_Z))) |-- (  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))"

abbreviation check_dict_case_entail_wit_3 :: "bool" where
  "check_dict_case_entail_wit_3 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id709::int. (\<forall> i::int. (((((0 <= r_id709) & (r_id709 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id709 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id709 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id711::int. (((0 <= r_id711) & (r_id711 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id711 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id711 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id711 rows ([] :: int list) :: (int list))) - 1) (Znth r_id711 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id712::int. (\<forall> i_id713::int. (((((0 <= r_id712) & (r_id712 < dict_size)) & (0 <= i_id713)) & (i_id713 < ((Zlength (Znth r_id712 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id713 (Znth r_id712 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))"

abbreviation check_dict_case_entail_wit_4 :: "bool" where
  "check_dict_case_entail_wit_4 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id715::int. (\<forall> i::int. (((((0 <= r_id715) & (r_id715 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id715 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id715 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id717::int. (((0 <= r_id717) & (r_id717 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id717 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id717 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id717 rows ([] :: int list) :: (int list))) - 1) (Znth r_id717 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id718::int. (\<forall> i0::int. (((((0 <= r_id718) & (r_id718 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id718 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id718 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id720::int. (((0 <= r_id720) & (r_id720 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id720 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id720 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id720 rows ([] :: int list) :: (int list))) - 1) (Znth r_id720 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id721::int. (\<forall> i_id722::int. (((((0 <= r_id721) & (r_id721 < dict_size)) & (0 <= i_id722)) & (i_id722 < ((Zlength (Znth r_id721 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i_id722 (Znth r_id721 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation check_dict_case_entail_wit_4_split_goal_1 :: "bool" where
  "check_dict_case_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id724::int. (\<forall> i::int. (((((0 <= r_id724) & (r_id724 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id724 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id724 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 < (Zlength (Znth k rows ([] :: int list) :: (int list))))))"

abbreviation check_dict_case_entail_wit_5_1 :: "bool" where
  "check_dict_case_entail_wit_5_1 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id727::int. (\<forall> i0::int. (((((0 <= r_id727) & (r_id727 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id727 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id727 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id729::int. (((0 <= r_id729) & (r_id729 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id729 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id729 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id729 rows ([] :: int list) :: (int list))) - 1) (Znth r_id729 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id730::int. (\<forall> i0_id731::int. (((((0 <= r_id730) & (r_id730 < dict_size)) & (0 <= i0_id731)) & (i0_id731 < ((Zlength (Znth r_id730 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id731 (Znth r_id730 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id732::int. (((0 <= r_id732) & (r_id732 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id732 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id732 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id732 rows ([] :: int list) :: (int list))) - 1) (Znth r_id732 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id733::int. (\<forall> i0_id734::int. (((((0 <= r_id733) & (r_id733 < dict_size)) & (0 <= i0_id734)) & (i0_id734 < ((Zlength (Znth r_id733 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id734 (Znth r_id733 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation check_dict_case_entail_wit_5_1_split_goal_1 :: "bool" where
  "check_dict_case_entail_wit_5_1_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (dict_size::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id736::int. (\<forall> i0::int. (((((0 <= r_id736) & (r_id736 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id736 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id736 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))))"

abbreviation check_dict_case_entail_wit_5_2 :: "bool" where
  "check_dict_case_entail_wit_5_2 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id739::int. (\<forall> i0::int. (((((0 <= r_id739) & (r_id739 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id739 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id739 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id741::int. (((0 <= r_id741) & (r_id741 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id741 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id741 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id741 rows ([] :: int list) :: (int list))) - 1) (Znth r_id741 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id742::int. (\<forall> i0_id743::int. (((((0 <= r_id742) & (r_id742 < dict_size)) & (0 <= i0_id743)) & (i0_id743 < ((Zlength (Znth r_id742 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id743 (Znth r_id742 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))))))) \<or>
(
(\<forall> (rows::((int list) list)) (dict_size::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id744::int. (((0 <= r_id744) & (r_id744 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id744 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id744 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id744 rows ([] :: int list) :: (int list))) - 1) (Znth r_id744 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id745::int. (\<forall> i0_id746::int. (((((0 <= r_id745) & (r_id745 < dict_size)) & (0 <= i0_id746)) & (i0_id746 < ((Zlength (Znth r_id745 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id746 (Znth r_id745 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation check_dict_case_entail_wit_5_2_split_goal_1 :: "bool" where
  "check_dict_case_entail_wit_5_2_split_goal_1 \<equiv>
    (\<forall> (rows::((int list) list)) (dict_size::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) ~= 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id748::int. (\<forall> i0::int. (((((0 <= r_id748) & (r_id748 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id748 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id748 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((i + 1) < (Zlength (Znth k rows ([] :: int list) :: (int list))))))"

abbreviation check_dict_case_entail_wit_6 :: "bool" where
  "check_dict_case_entail_wit_6 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id751::int. (\<forall> i0::int. (((((0 <= r_id751) & (r_id751 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id751 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id751 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id753::int. (((0 <= r_id753) & (r_id753 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id753 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id753 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id753 rows ([] :: int list) :: (int list))) - 1) (Znth r_id753 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id754::int. (\<forall> i0_id755::int. (((((0 <= r_id754) & (r_id754 < dict_size)) & (0 <= i0_id755)) & (i0_id755 < ((Zlength (Znth r_id754 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id755 (Znth r_id754 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id756::int. (((0 <= r_id756) & (r_id756 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id756 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id756 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id756 rows ([] :: int list) :: (int list))) - 1) (Znth r_id756 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id757::int. (\<forall> i0_id758::int. (((((0 <= r_id757) & (r_id757 < dict_size)) & (0 <= i0_id758)) & (i0_id758 < ((Zlength (Znth r_id757 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id758 (Znth r_id757 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_entail_wit_6_split_goal_spatial :: "bool" where
  "check_dict_case_entail_wit_6_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id760::int. (\<forall> i0::int. (((((0 <= r_id760) & (r_id760 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id760 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id760 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_entail_wit_7 :: "bool" where
  "check_dict_case_entail_wit_7 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id763::int. (\<forall> i0::int. (((((0 <= r_id763) & (r_id763 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id763 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id763 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  \<lceil>(0 <= (k + 1))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id765::int. (((0 <= r_id765) & (r_id765 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id765 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id765 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id765 rows ([] :: int list) :: (int list))) - 1) (Znth r_id765 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id766::int. (\<forall> i::int. (((((0 <= r_id766) & (r_id766 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id766 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id766 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_1 :: "bool" where
  "check_dict_case_return_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (k::int) (islower::int) (isupper::int).
      ((k >= dict_size) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id769::int. (\<forall> i::int. (((((0 <= r_id769) & (r_id769 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth r_id769 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth r_id769 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_2 :: "bool" where
  "check_dict_case_return_wit_2 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id772::int. (\<forall> i0::int. (((((0 <= r_id772) & (r_id772 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id772 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id772 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id774::int. (((0 <= r_id774) & (r_id774 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id774 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id774 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id774 rows ([] :: int list) :: (int list))) - 1) (Znth r_id774 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id775::int. (\<forall> i0_id776::int. (((((0 <= r_id775) & (r_id775 < dict_size)) & (0 <= i0_id776)) & (i0_id776 < ((Zlength (Znth r_id775 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id776 (Znth r_id775 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_2_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_2_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((isupper + 1) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id778::int. (\<forall> i0::int. (((((0 <= r_id778) & (r_id778 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id778 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id778 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_3 :: "bool" where
  "check_dict_case_return_wit_3 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id781::int. (\<forall> i0::int. (((((0 <= r_id781) & (r_id781 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id781 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id781 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id783::int. (((0 <= r_id783) & (r_id783 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id783 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id783 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id783 rows ([] :: int list) :: (int list))) - 1) (Znth r_id783 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id784::int. (\<forall> i0_id785::int. (((((0 <= r_id784) & (r_id784 < dict_size)) & (0 <= i0_id785)) & (i0_id785 < ((Zlength (Znth r_id784 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id785 (Znth r_id784 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_3_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_3_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((1 + islower) = 2) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id787::int. (\<forall> i0::int. (((((0 <= r_id787) & (r_id787 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id787 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id787 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_4 :: "bool" where
  "check_dict_case_return_wit_4 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id790::int. (\<forall> i0::int. (((((0 <= r_id790) & (r_id790 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id790 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id790 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id792::int. (((0 <= r_id792) & (r_id792 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id792 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id792 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id792 rows ([] :: int list) :: (int list))) - 1) (Znth r_id792 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id793::int. (\<forall> i0_id794::int. (((((0 <= r_id793) & (r_id793 < dict_size)) & (0 <= i0_id794)) & (i0_id794 < ((Zlength (Znth r_id793 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id794 (Znth r_id793 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_4_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_4_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id796::int. (\<forall> i0::int. (((((0 <= r_id796) & (r_id796 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id796 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id796 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_5 :: "bool" where
  "check_dict_case_return_wit_5 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id799::int. (\<forall> i0::int. (((((0 <= r_id799) & (r_id799 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id799 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id799 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id801::int. (((0 <= r_id801) & (r_id801 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id801 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id801 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id801 rows ([] :: int list) :: (int list))) - 1) (Znth r_id801 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id802::int. (\<forall> i0_id803::int. (((((0 <= r_id802) & (r_id802 < dict_size)) & (0 <= i0_id803)) & (i0_id803 < ((Zlength (Znth r_id802 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id803 (Znth r_id802 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_5_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_5_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) < 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id805::int. (\<forall> i0::int. (((((0 <= r_id805) & (r_id805 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id805 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id805 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_6 :: "bool" where
  "check_dict_case_return_wit_6 \<equiv>
    (
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id808::int. (\<forall> i0::int. (((((0 <= r_id808) & (r_id808 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id808 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id808 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))) \<or>
(
(\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r_id810::int. (((0 <= r_id810) & (r_id810 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id810 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id810 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id810 rows ([] :: int list) :: (int list))) - 1) (Znth r_id810 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id811::int. (\<forall> i0_id812::int. (((((0 <= r_id811) & (r_id811 < dict_size)) & (0 <= i0_id812)) & (i0_id812 < ((Zlength (Znth r_id811 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id812 (Znth r_id811 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows))))))"

abbreviation check_dict_case_return_wit_6_split_goal_spatial :: "bool" where
  "check_dict_case_return_wit_6_split_goal_spatial \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id814::int. (\<forall> i0::int. (((((0 <= r_id814) & (r_id814 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id814 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id814 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_return_wit_7 :: "bool" where
  "check_dict_case_return_wit_7 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int).
      ((dict_size = 0) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth k rows ([] :: int list) :: (int list)))) & ((Zlength (Znth k rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth k rows ([] :: int list) :: (int list))) - 1) (Znth k rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> k_id817::int. (\<forall> i::int. (((((0 <= k_id817) & (k_id817 < dict_size)) & (0 <= i)) & (i < ((Zlength (Znth k_id817 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i (Znth k_id817 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      ((  (CharPtrArray2.full keys dict_size rows)) |-- (  (CharPtrArray2.full keys dict_size rows)))))"

abbreviation check_dict_case_partial_solve_wit_1 :: "bool" where
  "check_dict_case_partial_solve_wit_1 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      ((0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id820::int. (\<forall> i0::int. (((((0 <= r_id820) & (r_id820 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id820 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id820 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)
  ** (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id822::int. (((0 <= r_id822) & (r_id822 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id822 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id822 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id822 rows ([] :: int list) :: (int list))) - 1) (Znth r_id822 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id823::int. (\<forall> i0_id824::int. (((((0 <= r_id823) & (r_id823 < dict_size)) & (0 <= i0_id824)) & (i0_id824 < ((Zlength (Znth r_id823 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id824 (Znth r_id823 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_2 :: "bool" where
  "check_dict_case_partial_solve_wit_2 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id826::int. (\<forall> i0::int. (((((0 <= r_id826) & (r_id826 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id826 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id826 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id828::int. (((0 <= r_id828) & (r_id828 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id828 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id828 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id828 rows ([] :: int list) :: (int list))) - 1) (Znth r_id828 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id829::int. (\<forall> i0_id830::int. (((((0 <= r_id829) & (r_id829 < dict_size)) & (0 <= i0_id830)) & (i0_id830 < ((Zlength (Znth r_id829 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id830 (Znth r_id829 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_3 :: "bool" where
  "check_dict_case_partial_solve_wit_3 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id832::int. (\<forall> i0::int. (((((0 <= r_id832) & (r_id832 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id832 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id832 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id834::int. (((0 <= r_id834) & (r_id834 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id834 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id834 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id834 rows ([] :: int list) :: (int list))) - 1) (Znth r_id834 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id835::int. (\<forall> i0_id836::int. (((((0 <= r_id835) & (r_id835 < dict_size)) & (0 <= i0_id836)) & (i0_id836 < ((Zlength (Znth r_id835 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id836 (Znth r_id835 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_4 :: "bool" where
  "check_dict_case_partial_solve_wit_4 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id838::int. (\<forall> i0::int. (((((0 <= r_id838) & (r_id838 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id838 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id838 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id840::int. (((0 <= r_id840) & (r_id840 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id840 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id840 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id840 rows ([] :: int list) :: (int list))) - 1) (Znth r_id840 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id841::int. (\<forall> i0_id842::int. (((((0 <= r_id841) & (r_id841 < dict_size)) & (0 <= i0_id842)) & (i0_id842 < ((Zlength (Znth r_id841 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id842 (Znth r_id841 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_5 :: "bool" where
  "check_dict_case_partial_solve_wit_5 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id844::int. (\<forall> i0::int. (((((0 <= r_id844) & (r_id844 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id844 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id844 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id846::int. (((0 <= r_id846) & (r_id846 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id846 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id846 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id846 rows ([] :: int list) :: (int list))) - 1) (Znth r_id846 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id847::int. (\<forall> i0_id848::int. (((((0 <= r_id847) & (r_id847 < dict_size)) & (0 <= i0_id848)) & (i0_id848 < ((Zlength (Znth r_id847 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id848 (Znth r_id847 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_6 :: "bool" where
  "check_dict_case_partial_solve_wit_6 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id850::int. (\<forall> i0::int. (((((0 <= r_id850) & (r_id850 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id850 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id850 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id852::int. (((0 <= r_id852) & (r_id852 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id852 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id852 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id852 rows ([] :: int list) :: (int list))) - 1) (Znth r_id852 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id853::int. (\<forall> i0_id854::int. (((((0 <= r_id853) & (r_id853 < dict_size)) & (0 <= i0_id854)) & (i0_id854 < ((Zlength (Znth r_id853 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id854 (Znth r_id853 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_7 :: "bool" where
  "check_dict_case_partial_solve_wit_7 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id856::int. (\<forall> i0::int. (((((0 <= r_id856) & (r_id856 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id856 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id856 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id858::int. (((0 <= r_id858) & (r_id858 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id858 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id858 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id858 rows ([] :: int list) :: (int list))) - 1) (Znth r_id858 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id859::int. (\<forall> i0_id860::int. (((((0 <= r_id859) & (r_id859 < dict_size)) & (0 <= i0_id860)) & (i0_id860 < ((Zlength (Znth r_id859 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id860 (Znth r_id859 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_8 :: "bool" where
  "check_dict_case_partial_solve_wit_8 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id862::int. (\<forall> i0::int. (((((0 <= r_id862) & (r_id862 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id862 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id862 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id864::int. (((0 <= r_id864) & (r_id864 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id864 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id864 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id864 rows ([] :: int list) :: (int list))) - 1) (Znth r_id864 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id865::int. (\<forall> i0_id866::int. (((((0 <= r_id865) & (r_id865 < dict_size)) & (0 <= i0_id866)) & (i0_id866 < ((Zlength (Znth r_id865 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id866 (Znth r_id865 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_9 :: "bool" where
  "check_dict_case_partial_solve_wit_9 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id868::int. (\<forall> i0::int. (((((0 <= r_id868) & (r_id868 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id868 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id868 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id870::int. (((0 <= r_id870) & (r_id870 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id870 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id870 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id870 rows ([] :: int list) :: (int list))) - 1) (Znth r_id870 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id871::int. (\<forall> i0_id872::int. (((((0 <= r_id871) & (r_id871 < dict_size)) & (0 <= i0_id872)) & (i0_id872 < ((Zlength (Znth r_id871 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id872 (Znth r_id871 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_10 :: "bool" where
  "check_dict_case_partial_solve_wit_10 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id874::int. (\<forall> i0::int. (((((0 <= r_id874) & (r_id874 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id874 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id874 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id876::int. (((0 <= r_id876) & (r_id876 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id876 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id876 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id876 rows ([] :: int list) :: (int list))) - 1) (Znth r_id876 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id877::int. (\<forall> i0_id878::int. (((((0 <= r_id877) & (r_id877 < dict_size)) & (0 <= i0_id878)) & (i0_id878 < ((Zlength (Znth r_id877 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id878 (Znth r_id877 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_11 :: "bool" where
  "check_dict_case_partial_solve_wit_11 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id880::int. (\<forall> i0::int. (((((0 <= r_id880) & (r_id880 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id880 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id880 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id882::int. (((0 <= r_id882) & (r_id882 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id882 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id882 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id882 rows ([] :: int list) :: (int list))) - 1) (Znth r_id882 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id883::int. (\<forall> i0_id884::int. (((((0 <= r_id883) & (r_id883 < dict_size)) & (0 <= i0_id884)) & (i0_id884 < ((Zlength (Znth r_id883 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id884 (Znth r_id883 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_12 :: "bool" where
  "check_dict_case_partial_solve_wit_12 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id886::int. (\<forall> i0::int. (((((0 <= r_id886) & (r_id886 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id886 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id886 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id888::int. (((0 <= r_id888) & (r_id888 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id888 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id888 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id888 rows ([] :: int list) :: (int list))) - 1) (Znth r_id888 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id889::int. (\<forall> i0_id890::int. (((((0 <= r_id889) & (r_id889 < dict_size)) & (0 <= i0_id890)) & (i0_id890 < ((Zlength (Znth r_id889 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id890 (Znth r_id889 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

abbreviation check_dict_case_partial_solve_wit_13 :: "bool" where
  "check_dict_case_partial_solve_wit_13 \<equiv>
    (\<forall> (rows::((int list) list)) (keys::int) (dict_size::int) (row_ptr::int) (i::int) (k::int) (islower::int) (isupper::int).
      (((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65) \<longrightarrow>
      ((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < (Zlength (Znth k rows ([] :: int list) :: (int list)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < dict_size) \<longrightarrow>
      (0 <= dict_size) \<longrightarrow>
      (dict_size <= 100) \<longrightarrow>
      ((Zlength rows) = dict_size) \<longrightarrow>
      (\<forall> r::int. (((0 <= r) & (r < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r rows ([] :: int list) :: (int list))) - 1) (Znth r rows ([] :: int list) :: (int list)) (0::int) :: int) = 0)))) \<longrightarrow>
      (\<forall> r_id892::int. (\<forall> i0::int. (((((0 <= r_id892) & (r_id892 < dict_size)) & (0 <= i0)) & (i0 < ((Zlength (Znth r_id892 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0 (Znth r_id892 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0)))) \<longrightarrow>
      (0 <= islower) \<longrightarrow>
      (islower <= 1) \<longrightarrow>
      (0 <= isupper) \<longrightarrow>
      (isupper <= 1) \<longrightarrow>
      ((  (CharArray.full row_ptr (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)) |-- (  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) <= 122)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 97)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) > 90)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) >= 65)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (Znth k rows ([] :: int list) :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < (Zlength (Znth k rows ([] :: int list) :: (int list))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < dict_size)\<rceil>\<^sub>p &&
  \<lceil>(0 <= dict_size)\<rceil>\<^sub>p &&
  \<lceil>(dict_size <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength rows) = dict_size)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id894::int. (((0 <= r_id894) & (r_id894 < dict_size)) \<longrightarrow> (((0 < (Zlength (Znth r_id894 rows ([] :: int list) :: (int list)))) & ((Zlength (Znth r_id894 rows ([] :: int list) :: (int list))) <= 100)) & ((Znth ((Zlength (Znth r_id894 rows ([] :: int list) :: (int list))) - 1) (Znth r_id894 rows ([] :: int list) :: (int list)) (0::int) :: int) = 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> r_id895::int. (\<forall> i0_id896::int. (((((0 <= r_id895) & (r_id895 < dict_size)) & (0 <= i0_id896)) & (i0_id896 < ((Zlength (Znth r_id895 rows ([] :: int list) :: (int list))) - 1))) \<longrightarrow> ((Znth i0_id896 (Znth r_id895 rows ([] :: int list) :: (int list)) (0::int) :: int) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= islower)\<rceil>\<^sub>p &&
  \<lceil>(islower <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= isupper)\<rceil>\<^sub>p &&
  \<lceil>(isupper <= 1)\<rceil>\<^sub>p
  &&  (store_char (row_ptr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (Znth k rows ([] :: int list) :: (int list)) 0))
  ** (CharArray.missing_i row_ptr i (0::int) (Zlength (Znth k rows ([] :: int list) :: (int list))) (Znth k rows ([] :: int list) :: (int list)))
  ** (CharPtrArray2.missing_i keys dict_size k row_ptr rows)
  ** ((keys + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_ptr)))) # PTR |-> row_ptr)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Znth", "Zlength", "CharArray.full", "CharPtrArray2.missing_i", "CharPtrArray2.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + CharPtrArray2D_goal_Operations  + qcp_strategy_1: ptr_array2_strategy_goal.ptr_array2_Strategy_Correct 
+
  assumes proof_of_check_dict_case_safety_wit_1: "check_dict_case_safety_wit_1"
  and proof_of_check_dict_case_safety_wit_2: "check_dict_case_safety_wit_2"
  and proof_of_check_dict_case_safety_wit_3: "check_dict_case_safety_wit_3"
  and proof_of_check_dict_case_safety_wit_4: "check_dict_case_safety_wit_4"
  and proof_of_check_dict_case_safety_wit_5: "check_dict_case_safety_wit_5"
  and proof_of_check_dict_case_safety_wit_6: "check_dict_case_safety_wit_6"
  and proof_of_check_dict_case_safety_wit_7: "check_dict_case_safety_wit_7"
  and proof_of_check_dict_case_safety_wit_8: "check_dict_case_safety_wit_8"
  and proof_of_check_dict_case_safety_wit_9: "check_dict_case_safety_wit_9"
  and proof_of_check_dict_case_safety_wit_10: "check_dict_case_safety_wit_10"
  and proof_of_check_dict_case_safety_wit_11: "check_dict_case_safety_wit_11"
  and proof_of_check_dict_case_safety_wit_12: "check_dict_case_safety_wit_12"
  and proof_of_check_dict_case_safety_wit_13: "check_dict_case_safety_wit_13"
  and proof_of_check_dict_case_safety_wit_14: "check_dict_case_safety_wit_14"
  and proof_of_check_dict_case_safety_wit_15: "check_dict_case_safety_wit_15"
  and proof_of_check_dict_case_safety_wit_16: "check_dict_case_safety_wit_16"
  and proof_of_check_dict_case_safety_wit_17: "check_dict_case_safety_wit_17"
  and proof_of_check_dict_case_safety_wit_18: "check_dict_case_safety_wit_18"
  and proof_of_check_dict_case_safety_wit_19: "check_dict_case_safety_wit_19"
  and proof_of_check_dict_case_safety_wit_20: "check_dict_case_safety_wit_20"
  and proof_of_check_dict_case_safety_wit_21: "check_dict_case_safety_wit_21"
  and proof_of_check_dict_case_safety_wit_22: "check_dict_case_safety_wit_22"
  and proof_of_check_dict_case_safety_wit_23: "check_dict_case_safety_wit_23"
  and proof_of_check_dict_case_safety_wit_24: "check_dict_case_safety_wit_24"
  and proof_of_check_dict_case_safety_wit_25: "check_dict_case_safety_wit_25"
  and proof_of_check_dict_case_safety_wit_26: "check_dict_case_safety_wit_26"
  and proof_of_check_dict_case_safety_wit_27: "check_dict_case_safety_wit_27"
  and proof_of_check_dict_case_safety_wit_28: "check_dict_case_safety_wit_28"
  and proof_of_check_dict_case_safety_wit_29: "check_dict_case_safety_wit_29"
  and proof_of_check_dict_case_safety_wit_30: "check_dict_case_safety_wit_30"
  and proof_of_check_dict_case_safety_wit_31: "check_dict_case_safety_wit_31"
  and proof_of_check_dict_case_safety_wit_32: "check_dict_case_safety_wit_32"
  and proof_of_check_dict_case_safety_wit_33: "check_dict_case_safety_wit_33"
  and proof_of_check_dict_case_safety_wit_34: "check_dict_case_safety_wit_34"
  and proof_of_check_dict_case_safety_wit_35: "check_dict_case_safety_wit_35"
  and proof_of_check_dict_case_safety_wit_36: "check_dict_case_safety_wit_36"
  and proof_of_check_dict_case_safety_wit_37: "check_dict_case_safety_wit_37"
  and proof_of_check_dict_case_safety_wit_38: "check_dict_case_safety_wit_38"
  and proof_of_check_dict_case_safety_wit_39: "check_dict_case_safety_wit_39"
  and proof_of_check_dict_case_safety_wit_40: "check_dict_case_safety_wit_40"
  and proof_of_check_dict_case_safety_wit_41: "check_dict_case_safety_wit_41"
  and proof_of_check_dict_case_safety_wit_42: "check_dict_case_safety_wit_42"
  and proof_of_check_dict_case_safety_wit_43: "check_dict_case_safety_wit_43"
  and proof_of_check_dict_case_safety_wit_44: "check_dict_case_safety_wit_44"
  and proof_of_check_dict_case_safety_wit_45: "check_dict_case_safety_wit_45"
  and proof_of_check_dict_case_entail_wit_1: "check_dict_case_entail_wit_1"
  and proof_of_check_dict_case_entail_wit_2: "check_dict_case_entail_wit_2"
  and proof_of_check_dict_case_entail_wit_3: "check_dict_case_entail_wit_3"
  and proof_of_check_dict_case_entail_wit_4: "check_dict_case_entail_wit_4"
  and proof_of_check_dict_case_entail_wit_5_1: "check_dict_case_entail_wit_5_1"
  and proof_of_check_dict_case_entail_wit_5_2: "check_dict_case_entail_wit_5_2"
  and proof_of_check_dict_case_entail_wit_6: "check_dict_case_entail_wit_6"
  and proof_of_check_dict_case_entail_wit_7: "check_dict_case_entail_wit_7"
  and proof_of_check_dict_case_return_wit_1: "check_dict_case_return_wit_1"
  and proof_of_check_dict_case_return_wit_2: "check_dict_case_return_wit_2"
  and proof_of_check_dict_case_return_wit_3: "check_dict_case_return_wit_3"
  and proof_of_check_dict_case_return_wit_4: "check_dict_case_return_wit_4"
  and proof_of_check_dict_case_return_wit_5: "check_dict_case_return_wit_5"
  and proof_of_check_dict_case_return_wit_6: "check_dict_case_return_wit_6"
  and proof_of_check_dict_case_return_wit_7: "check_dict_case_return_wit_7"
  and proof_of_check_dict_case_partial_solve_wit_1: "check_dict_case_partial_solve_wit_1"
  and proof_of_check_dict_case_partial_solve_wit_2: "check_dict_case_partial_solve_wit_2"
  and proof_of_check_dict_case_partial_solve_wit_3: "check_dict_case_partial_solve_wit_3"
  and proof_of_check_dict_case_partial_solve_wit_4: "check_dict_case_partial_solve_wit_4"
  and proof_of_check_dict_case_partial_solve_wit_5: "check_dict_case_partial_solve_wit_5"
  and proof_of_check_dict_case_partial_solve_wit_6: "check_dict_case_partial_solve_wit_6"
  and proof_of_check_dict_case_partial_solve_wit_7: "check_dict_case_partial_solve_wit_7"
  and proof_of_check_dict_case_partial_solve_wit_8: "check_dict_case_partial_solve_wit_8"
  and proof_of_check_dict_case_partial_solve_wit_9: "check_dict_case_partial_solve_wit_9"
  and proof_of_check_dict_case_partial_solve_wit_10: "check_dict_case_partial_solve_wit_10"
  and proof_of_check_dict_case_partial_solve_wit_11: "check_dict_case_partial_solve_wit_11"
  and proof_of_check_dict_case_partial_solve_wit_12: "check_dict_case_partial_solve_wit_12"
  and proof_of_check_dict_case_partial_solve_wit_13: "check_dict_case_partial_solve_wit_13"

end
