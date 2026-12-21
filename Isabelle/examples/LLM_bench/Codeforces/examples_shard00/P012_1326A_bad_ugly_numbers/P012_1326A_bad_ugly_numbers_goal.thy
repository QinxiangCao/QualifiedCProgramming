theory P012_1326A_bad_ugly_numbers_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P012_1326A_bad_ugly_numbers_lib"
begin

named_theorems P012_1326A_bad_ugly_numbers_goal_vc_proofs "Primary VC proofs"

locale P012_1326A_bad_ugly_numbers_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n = 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>((1::int) ~= (INT_MIN))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n = 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(50 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 50)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (store_char (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 50)
  ** (CharArray.undef_seg out (1::int) (100001::int))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((51::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((51::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.seg out (0::int) i chars)
  ** (CharArray.undef_seg out i (100001::int))) |-- (  \<lceil>(51 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 51)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.seg out (0::int) i chars)
  ** (CharArray.undef_seg out i (100001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (store_char (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 50)
  ** (CharArray.undef_seg out (1::int) (100001::int))) |-- (  EX chars::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = 1)\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((1 <= k) & (k < 1)) \<longrightarrow> ((Znth k chars 0) = 51)))\<rceil>\<^sub>p
  &&  (CharArray.seg out (0::int) (1::int) chars)
  ** (CharArray.undef_seg out (1::int) (100001::int))))))) \<or>
(
(\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (store_char (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 50)) |-- (  EX chars::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = 1)\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id456::int. (((1 <= k_id456) & (k_id456 < 1)) \<longrightarrow> ((Znth k_id456 chars 0) = 51)))\<rceil>\<^sub>p
  &&  (CharArray.seg out (0::int) (1::int) chars))))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((51::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))) |-- (  EX chars_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars_2 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id458::int. (((1 <= k_id458) & (k_id458 < (i + 1))) \<longrightarrow> ((Znth k_id458 chars_2 0) = 51)))\<rceil>\<^sub>p
  &&  (CharArray.seg out (0::int) (i + 1) chars_2)
  ** (CharArray.undef_seg out (i + 1) (100001::int))))))) \<or>
(
(\<forall> (n::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k_id459::int. (((1 <= k_id459) & (k_id459 < i)) \<longrightarrow> ((Znth k_id459 chars 0) = 51))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id460::int. (((1 <= k_id460) & (k_id460 < (i + 1))) \<longrightarrow> ((Znth k_id460 (chars @ ((51::int) # ([] :: int list))) 0) = 51)))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 (chars @ ((51::int) # ([] :: int list))) 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>((Zlength (chars @ ((51::int) # ([] :: int list)))) = (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      (\<forall> k_id462::int. (((1 <= k_id462) & (k_id462 < (i + 1))) \<longrightarrow> ((Znth k_id462 (chars @ ((51::int) # ([] :: int list))) 0) = 51)))))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (n::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((Znth 0 (chars @ ((51::int) # ([] :: int list))) 0) = 50)))"

abbreviation solver_entail_wit_2_split_goal_3 :: "bool" where
  "solver_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (n::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((Zlength (chars @ ((51::int) # ([] :: int list)))) = (i + 1))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))) |-- (  EX digits::(int list). EX chars_2::(int list).
  \<lceil>(Spec n (Some digits :: ((int list) option)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars_2) = (Zlength digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id466::int. (((0 <= i_id466) & (i_id466 < (Zlength digits))) \<longrightarrow> ((Znth i_id466 chars_2 0) = ((Znth i_id466 digits 0) + 48))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength digits))\<rceil>\<^sub>p
  &&  (CharArray.full out ((Zlength chars_2) + 1) (chars_2 @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength chars_2) + 1) (100001::int))))))) \<or>
(
(\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k_id467::int. (((1 <= k_id467) & (k_id467 < i)) \<longrightarrow> ((Znth k_id467 chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))) |-- (  EX digits::(int list). EX chars_2::(int list).
  \<lceil>(Spec n (Some digits :: ((int list) option)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars_2) = (Zlength digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id468::int. (((0 <= i_id468) & (i_id468 < (Zlength digits))) \<longrightarrow> ((Znth i_id468 chars_2 0) = ((Znth i_id468 digits 0) + 48))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength digits))\<rceil>\<^sub>p
  &&  (CharArray.full out ((Zlength chars_2) + 1) (chars_2 @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength chars_2) + 1) (100001::int)))))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n = 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (CharArray.undef_full out (100001::int))) |-- (  (\<lceil>((-(1::int)) = (-1))\<rceil>\<^sub>p &&
  \<lceil>(Spec n (None :: ((int list) option)))\<rceil>\<^sub>p
  &&  (CharArray.undef_full out (100001::int)))
  ||
  (EX digits::(int list). EX chars::(int list).
  \<lceil>(Spec n (Some digits :: ((int list) option)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = (Zlength digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < (Zlength digits))) \<longrightarrow> ((Znth i chars 0) = ((Znth i digits 0) + 48))))\<rceil>\<^sub>p &&
  \<lceil>((-1) = (Zlength digits))\<rceil>\<^sub>p
  &&  (CharArray.full out ((Zlength chars) + 1) (chars @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength chars) + 1) (100001::int)))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(n ~= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (1::int) (100001::int))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) i chars)
  ** (CharArray.undef_seg out i (100001::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = i)\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id471::int. (((1 <= k_id471) & (k_id471 < i)) \<longrightarrow> ((Znth k_id471 chars 0) = 51)))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))
  ** (CharArray.seg out (0::int) i chars)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) i chars)
  ** (CharArray.undef_seg out i (100001::int))) |-- (  \<lceil>(i >= n)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = i)\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id473::int. (((1 <= k_id473) & (k_id473 < i)) \<longrightarrow> ((Znth k_id473 chars 0) = 51)))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_missing_i out n i (100001::int))
  ** (CharArray.seg out (0::int) i chars)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.undef_missing_i", "None", "CharArray.full", "Some", "Spec", "CharArray.seg", "Zlength", "CharArray.undef_seg", "CharArray.undef_full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P012_1326A_bad_ugly_numbers_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_safety_wit_5: "solver_safety_wit_5"
  and proof_of_solver_safety_wit_6: "solver_safety_wit_6"
  and proof_of_solver_safety_wit_7: "solver_safety_wit_7"
  and proof_of_solver_safety_wit_8: "solver_safety_wit_8"
  and proof_of_solver_safety_wit_9: "solver_safety_wit_9"
  and proof_of_solver_safety_wit_10: "solver_safety_wit_10"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
