theory multiinv_examples_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems multiinv_examples_goal_vc_proofs "Primary VC proofs"

locale multiinv_examples_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation example_safety_wit_1 :: "bool" where
  "example_safety_wit_1 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(50 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 50)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_2_neq :: "bool" where
  "example_safety_wit_2_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(100 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 100)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_3_neq :: "bool" where
  "example_safety_wit_3_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 >= 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_4_neq :: "bool" where
  "example_safety_wit_4_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(50 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 50)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_5_neq :: "bool" where
  "example_safety_wit_5_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 < 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>((x_2 + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x_2 + 1))\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_6_neq :: "bool" where
  "example_safety_wit_6_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 < 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_7_neq :: "bool" where
  "example_safety_wit_7_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>((x_2 + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x_2 + 1))\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_8_neq :: "bool" where
  "example_safety_wit_8_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_9_neq :: "bool" where
  "example_safety_wit_9_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> (x_2 + 1))
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>((y + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (y + 1))\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_10_neq :: "bool" where
  "example_safety_wit_10_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> (x_2 + 1))
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_11_eq :: "bool" where
  "example_safety_wit_11_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 >= 50) \<longrightarrow>
      (x_3 < 100) \<longrightarrow>
      (x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> (x_3 + 1))
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_2)) |-- (  \<lceil>((y_2 + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (y_2 + 1))\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_12_eq :: "bool" where
  "example_safety_wit_12_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 >= 50) \<longrightarrow>
      (x_3 < 100) \<longrightarrow>
      (x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> (x_3 + 1))
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_13_eq :: "bool" where
  "example_safety_wit_13_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 >= 50) \<longrightarrow>
      (x_3 < 100) \<longrightarrow>
      (x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_3)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_2)) |-- (  \<lceil>((x_3 + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x_3 + 1))\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_14_eq :: "bool" where
  "example_safety_wit_14_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 >= 50) \<longrightarrow>
      (x_3 < 100) \<longrightarrow>
      (x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_3)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_15_eq :: "bool" where
  "example_safety_wit_15_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_3)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_2)) |-- (  \<lceil>(100 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 100)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_16_eq :: "bool" where
  "example_safety_wit_16_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 < 100) \<longrightarrow>
      (x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_3)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_2)) |-- (  \<lceil>(50 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 50)\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_17_eq :: "bool" where
  "example_safety_wit_17_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 < 50) \<longrightarrow>
      (x_3 < 100) \<longrightarrow>
      (x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_3)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_18_eq :: "bool" where
  "example_safety_wit_18_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 ~= y_2) \<longrightarrow>
      (x_3 >= 100) \<longrightarrow>
      (x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_3)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation example_entail_wit_1_neq :: "bool" where
  "example_entail_wit_1_neq \<equiv>
    (\<forall> (x::int).
      ((x < 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x <= 50)\<rceil>\<^sub>p &&
  \<lceil>((50::int) = 50)\<rceil>\<^sub>p &&
  \<lceil>(x < 50)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation example_entail_wit_2_neq :: "bool" where
  "example_entail_wit_2_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(x_2 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(y <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(x_2 < 100)\<rceil>\<^sub>p &&
  \<lceil>(x_2 <= 50)\<rceil>\<^sub>p &&
  \<lceil>(y = 50)\<rceil>\<^sub>p &&
  \<lceil>(x < 50)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)))))"

abbreviation example_entail_wit_3_eq :: "bool" where
  "example_entail_wit_3_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 >= 50) \<longrightarrow>
      (x_3 < 100) \<longrightarrow>
      (x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((x_3 + 1) > 50)\<rceil>\<^sub>p &&
  \<lceil>((x_3 + 1) = (y_2 + 1))\<rceil>\<^sub>p &&
  \<lceil>(x_2 >= 50)\<rceil>\<^sub>p &&
  \<lceil>(x_2 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(y <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(x_2 < 100)\<rceil>\<^sub>p &&
  \<lceil>(x_2 <= 50)\<rceil>\<^sub>p &&
  \<lceil>(y = 50)\<rceil>\<^sub>p &&
  \<lceil>(x < 50)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation example_entail_wit_4_neq :: "bool" where
  "example_entail_wit_4_neq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 < 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((x_2 + 1) <= 50)\<rceil>\<^sub>p &&
  \<lceil>(y = 50)\<rceil>\<^sub>p &&
  \<lceil>(x < 50)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation example_entail_wit_5_eq :: "bool" where
  "example_entail_wit_5_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int).
      ((x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((x_2 + 1) > 50)\<rceil>\<^sub>p &&
  \<lceil>((x_2 + 1) = (y + 1))\<rceil>\<^sub>p &&
  \<lceil>(x_2 >= 50)\<rceil>\<^sub>p &&
  \<lceil>(x_2 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(y <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(x_2 < 100)\<rceil>\<^sub>p &&
  \<lceil>(x_2 <= 50)\<rceil>\<^sub>p &&
  \<lceil>(y = 50)\<rceil>\<^sub>p &&
  \<lceil>(x < 50)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation example_return_wit_1_eq :: "bool" where
  "example_return_wit_1_eq \<equiv>
    (\<forall> (x::int) (x_2::int) (y::int) (x_3::int) (y_2::int).
      ((x_3 = y_2) \<longrightarrow>
      (x_3 >= 100) \<longrightarrow>
      (x_3 > 50) \<longrightarrow>
      (x_3 = y_2) \<longrightarrow>
      (x_2 >= 50) \<longrightarrow>
      (x_2 >= INT_MIN) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (x_2 < 100) \<longrightarrow>
      (x_2 <= 50) \<longrightarrow>
      (y = 50) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((1::int) = 1)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation unmatched_safety_wit_1_skip :: "bool" where
  "unmatched_safety_wit_1_skip \<equiv>
    (\<forall> (x::int).
      ((x = 1) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation unmatched_safety_wit_2_skip :: "bool" where
  "unmatched_safety_wit_2_skip \<equiv>
    (\<forall> (x::int).
      ((x = 0) \<longrightarrow>
      (x = 1) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation unmatched_safety_wit_3_enter :: "bool" where
  "unmatched_safety_wit_3_enter \<equiv>
    (\<forall> (x::int) (x_2::int).
      ((x_2 = 0) \<longrightarrow>
      (x = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation unmatched_safety_wit_4_enter :: "bool" where
  "unmatched_safety_wit_4_enter \<equiv>
    (\<forall> (x::int) (x_2::int).
      ((x_2 ~= 0) \<longrightarrow>
      (x_2 = 0) \<longrightarrow>
      (x = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation unmatched_safety_wit_5_enter :: "bool" where
  "unmatched_safety_wit_5_enter \<equiv>
    (\<forall> (x::int) (x_2::int).
      ((x_2 = 0) \<longrightarrow>
      (x_2 = 0) \<longrightarrow>
      (x = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation unmatched_safety_wit_6_skip :: "bool" where
  "unmatched_safety_wit_6_skip \<equiv>
    (\<forall> (x::int).
      ((x ~= 0) \<longrightarrow>
      (x = 1) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation unmatched_entail_wit_1_enter :: "bool" where
  "unmatched_entail_wit_1_enter \<equiv>
    (\<forall> (x::int).
      ((x = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x = 0)\<rceil>\<^sub>p &&
  \<lceil>(x = 0)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation unmatched_return_wit_1_skip :: "bool" where
  "unmatched_return_wit_1_skip \<equiv>
    (\<forall> (x::int).
      ((x ~= 0) \<longrightarrow>
      (x = 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>(x = 1)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation unmatched_return_wit_2_enter :: "bool" where
  "unmatched_return_wit_2_enter \<equiv>
    (\<forall> (x::int) (x_2::int).
      ((x_2 = 0) \<longrightarrow>
      (x_2 = 0) \<longrightarrow>
      (x = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((1::int) = 1)\<rceil>\<^sub>p &&
  \<lceil>(x = 0)\<rceil>\<^sub>p
  &&  emp))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MAX", "INT_MIN"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + multiinv_examples_goal_Operations 
+
  assumes proof_of_example_safety_wit_1: "example_safety_wit_1"
  and proof_of_example_safety_wit_2_neq: "example_safety_wit_2_neq"
  and proof_of_example_safety_wit_3_neq: "example_safety_wit_3_neq"
  and proof_of_example_safety_wit_4_neq: "example_safety_wit_4_neq"
  and proof_of_example_safety_wit_5_neq: "example_safety_wit_5_neq"
  and proof_of_example_safety_wit_6_neq: "example_safety_wit_6_neq"
  and proof_of_example_safety_wit_7_neq: "example_safety_wit_7_neq"
  and proof_of_example_safety_wit_8_neq: "example_safety_wit_8_neq"
  and proof_of_example_safety_wit_9_neq: "example_safety_wit_9_neq"
  and proof_of_example_safety_wit_10_neq: "example_safety_wit_10_neq"
  and proof_of_example_safety_wit_11_eq: "example_safety_wit_11_eq"
  and proof_of_example_safety_wit_12_eq: "example_safety_wit_12_eq"
  and proof_of_example_safety_wit_13_eq: "example_safety_wit_13_eq"
  and proof_of_example_safety_wit_14_eq: "example_safety_wit_14_eq"
  and proof_of_example_safety_wit_15_eq: "example_safety_wit_15_eq"
  and proof_of_example_safety_wit_16_eq: "example_safety_wit_16_eq"
  and proof_of_example_safety_wit_17_eq: "example_safety_wit_17_eq"
  and proof_of_example_safety_wit_18_eq: "example_safety_wit_18_eq"
  and proof_of_example_entail_wit_1_neq: "example_entail_wit_1_neq"
  and proof_of_example_entail_wit_2_neq: "example_entail_wit_2_neq"
  and proof_of_example_entail_wit_3_eq: "example_entail_wit_3_eq"
  and proof_of_example_entail_wit_4_neq: "example_entail_wit_4_neq"
  and proof_of_example_entail_wit_5_eq: "example_entail_wit_5_eq"
  and proof_of_example_return_wit_1_eq: "example_return_wit_1_eq"
  and proof_of_unmatched_safety_wit_1_skip: "unmatched_safety_wit_1_skip"
  and proof_of_unmatched_safety_wit_2_skip: "unmatched_safety_wit_2_skip"
  and proof_of_unmatched_safety_wit_3_enter: "unmatched_safety_wit_3_enter"
  and proof_of_unmatched_safety_wit_4_enter: "unmatched_safety_wit_4_enter"
  and proof_of_unmatched_safety_wit_5_enter: "unmatched_safety_wit_5_enter"
  and proof_of_unmatched_safety_wit_6_skip: "unmatched_safety_wit_6_skip"
  and proof_of_unmatched_entail_wit_1_enter: "unmatched_entail_wit_1_enter"
  and proof_of_unmatched_return_wit_1_skip: "unmatched_return_wit_1_skip"
  and proof_of_unmatched_return_wit_2_enter: "unmatched_return_wit_2_enter"

end
