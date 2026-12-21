theory P011_460A_vasya_and_socks_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P011_460A_vasya_and_socks_lib"
begin

named_theorems P011_460A_vasya_and_socks_goal_vc_proofs "Primary VC proofs"

locale P011_460A_vasya_and_socks_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''days'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''days'') # INT |-> days)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n_2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''days'') # INT |-> days)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n_2)) |-- (  \<lceil>((days + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (days + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''days'') # INT |-> days)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n_2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''days'') # INT |-> (days + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n_2)) |-- (  \<lceil>((n_2 - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n_2 - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''days'') # INT |-> (days + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n_2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''days'') # INT |-> (days + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> (n_2 - 1))) |-- (  \<lceil>(((days + 1) ~= (INT_MIN)) | (m ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(m ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''days'') # INT |-> (days + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> (n_2 - 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''days'') # INT |-> (days + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> (n_2 - 1))) |-- (  \<lceil>(((n_2 - 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((n_2 - 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''days'') # INT |-> (days + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> (n_2 - 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(2 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 200)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(n = ((n + (0 \<div> m)) - 0))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> d::int. (((1 <= d) & (d <= 0)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> d_id453::int. (((1 <= d_id453) & (d_id453 <= 0)) \<longrightarrow> (((n + ((d_id453 - 1) \<div> m)) - (d_id453 - 1)) > 0)))\<rceil>\<^sub>p &&
  \<lceil>(n = ((n + (0 \<div> m)) - 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= 0)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0)))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (n = ((n + (0 \<div> m)) - 0))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(2 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (days + 1))\<rceil>\<^sub>p &&
  \<lceil>((days + 1) <= 200)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((n_2 - 1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((n_2 - 1) + 1) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(((n_2 - 1) + 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> d_id456::int. (((1 <= d_id456) & (d_id456 <= (days + 1))) \<longrightarrow> (((n + ((d_id456 - 1) \<div> m)) - (d_id456 - 1)) > 0)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d_id457::int. (((1 <= d_id457) & (d_id457 <= days)) \<longrightarrow> (((n + ((d_id457 - 1) \<div> m)) - (d_id457 - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> d_id458::int. (((1 <= d_id458) & (d_id458 <= (days + 1))) \<longrightarrow> (((n + ((d_id458 - 1) \<div> m)) - (d_id458 - 1)) > 0)))\<rceil>\<^sub>p &&
  \<lceil>(((((n + (days \<div> m)) - days) - 1) + 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))\<rceil>\<^sub>p &&
  \<lceil>((days + 1) <= 200)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      (\<forall> d_id460::int. (((1 <= d_id460) & (d_id460 <= (days + 1))) \<longrightarrow> (((n + ((d_id460 - 1) \<div> m)) - (d_id460 - 1)) > 0)))))"

abbreviation solver_entail_wit_2_1_split_goal_2 :: "bool" where
  "solver_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      (((((n + (days \<div> m)) - days) - 1) + 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))))"

abbreviation solver_entail_wit_2_1_split_goal_3 :: "bool" where
  "solver_entail_wit_2_1_split_goal_3 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((days + 1) <= 200)))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(2 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (days + 1))\<rceil>\<^sub>p &&
  \<lceil>((days + 1) <= 200)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (n_2 - 1))\<rceil>\<^sub>p &&
  \<lceil>((n_2 - 1) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((n_2 - 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> d_id464::int. (((1 <= d_id464) & (d_id464 <= (days + 1))) \<longrightarrow> (((n + ((d_id464 - 1) \<div> m)) - (d_id464 - 1)) > 0)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d_id465::int. (((1 <= d_id465) & (d_id465 <= days)) \<longrightarrow> (((n + ((d_id465 - 1) \<div> m)) - (d_id465 - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> d_id466::int. (((1 <= d_id466) & (d_id466 <= (days + 1))) \<longrightarrow> (((n + ((d_id466 - 1) \<div> m)) - (d_id466 - 1)) > 0)))\<rceil>\<^sub>p &&
  \<lceil>((((n + (days \<div> m)) - days) - 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))\<rceil>\<^sub>p &&
  \<lceil>((days + 1) <= 200)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      (\<forall> d_id468::int. (((1 <= d_id468) & (d_id468 <= (days + 1))) \<longrightarrow> (((n + ((d_id468 - 1) \<div> m)) - (d_id468 - 1)) > 0)))))"

abbreviation solver_entail_wit_2_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((((n + (days \<div> m)) - days) - 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))))"

abbreviation solver_entail_wit_2_2_split_goal_3 :: "bool" where
  "solver_entail_wit_2_2_split_goal_3 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((days + 1) <= 200)))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 <= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n m days)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 <= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d_id472::int. (((1 <= d_id472) & (d_id472 <= days)) \<longrightarrow> (((n + ((d_id472 - 1) \<div> m)) - (d_id472 - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n m days)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 <= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      (Spec n m days)))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P011_460A_vasya_and_socks_goal_Operations 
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
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"

end
